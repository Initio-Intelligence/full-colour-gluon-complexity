import GluonHardness.ColoredRegisterConvolution

/-! The bounded-memory realization has a finite instruction stream with a
quadratic number of full-table passes. No field storage depends on its length. -/
namespace ColoredRegisterSchedule
open ColoredCoordinatePasses ColoredRegisterConvolution ColoredTableMachine ColoredTransformTable ColoredArrayConvolution
variable {q m : ℕ} {R : Type} [Zero R] [Add R] [Sub R] [Mul R]
abbrev Code (m : ℕ) := List (Slot m × Instruction m)

def execute (c : Code m) (b : Memory R q m) : Memory R q m := c.foldl (fun t op => write op.1 op.2 t) b
private theorem append_code (c d : Code m) (b : Memory R q m) :
    execute (c++d) b=execute d (execute c b) := List.foldl_append

def coords (s : Slot m) (inv : Bool) (l : List (Fin m)) : Code m := l.map (fun i => (s,.coordinate s i inv))

private theorem exec_coords (s : Slot m) (inv : Bool) (l : List (Fin m)) (b : Memory R q m) :
    execute (coords s inv l) b=coordinates s inv l b := by
  induction l generalizing b with
  | nil => rfl
  | cons i l ih => exact ih _

def stage (t : Key m) : Code m :=
  (.rank t.1 t.2,.mask (.input t.1) t.2) :: coords (.rank t.1 t.2) false (order m)
private theorem exec_stage (t : Key m) (b : Memory R q m) : execute (stage t) b=loadRank t b :=
  exec_coords ..

private def index (m k : ℕ) : Fin (m+1) := ⟨k%(m+1),Nat.mod_lt _ (by omega)⟩
def multiply (k i : ℕ) : Code m :=
  (.accumulator,.zero) :: (List.range i).map (fun j => (.accumulator,.productAdd (index m j) (index m (k-j))))

private theorem exec_multiply (k i : ℕ) (b : Memory R q m) : execute (multiply k i) b=accumulate k i b := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have he : (multiply k (i+1) : Code m) = multiply k i ++
        [(.accumulator,.productAdd (index m i) (index m (k-i)))] := by simp [multiply,List.range_succ]
    rw [he,append_code,ih]
    rfl

def resultStage (k : Fin (m+1)) : Code m :=
  multiply k.val (k.val+1) ++ coords .accumulator true (order m).reverse ++ [(.output,.selectRank k)]

private theorem exec_result (k : Fin (m+1)) (b : Memory R q m) : execute (resultStage k) b=finishRank k b := by
  simp only [resultStage,append_code,exec_multiply,exec_coords]
  rfl

private theorem execute_prepare (l : List (Key m)) (b : Memory R q m) :
    execute (l.reverse.flatMap stage) b=prepare l b := by
  induction l with
  | nil => rfl
  | cons t l ih => simp [List.reverse_cons,append_code,ih,prepare,exec_stage]

private theorem execute_finish (l : List (Fin (m+1))) (b : Memory R q m) :
    execute (l.reverse.flatMap resultStage) b=finish l b := by
  induction l with
  | nil => rfl
  | cons k l ih => simp [List.reverse_cons,append_code,ih,finish,exec_result]

def program (m : ℕ) : Code m :=
  (keys m).reverse.flatMap stage ++ (List.finRange (m+1)).reverse.flatMap resultStage

theorem correct (a b : Table R q m) :
    (execute (program m) (initial a b)).output=(convolution a b).result := by
  rw [program,append_code,execute_prepare,execute_finish]
  exact run_correct a b

private theorem length_flat {A B : Type*} (l : List A) (f : A → List B) (N : ℕ)
    (h : ∀ i,(f i).length≤N) : (l.flatMap f).length≤ l.length*N := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    rw [Nat.succ_mul l.length N]; have := h a; omega

theorem instruction_count (m : ℕ) : (program m).length≤6*(m+1)^2 := by
  have a := length_flat (keys m).reverse stage (m+1) (by
    intro t; simp [stage,coords,order_length])
  have b := length_flat (List.finRange (m+1)).reverse resultStage (2*m+4) (by
    intro k; simp [resultStage,multiply,coords,order_length]; omega)
  simp only [keys,List.length_reverse,List.length_append,List.length_ofFn,List.length_finRange] at a b
  simp only [program,keys,List.length_append]
  nlinarith

/-- At most two field gates are evaluated per word in a primitive instruction:
the product-add needs one multiplication and one addition. -/
def scalarOps (op : Instruction m) (x : Word q m) : ℕ := match op with
  | .zero | .mask .. | .selectRank .. => 0
  | .coordinate _ i _ => if (x i).isSome then 1 else 0
  | .productAdd .. => 2

theorem scalar_work (q m : ℕ) :
    ((program m).map (fun op => ∑ x : Word q m, scalarOps op.2 x)).sum ≤ 12*(m+1)^2*(q+1)^m := by
  have opbound (op : Slot m × Instruction m) : (∑ x : Word q m,scalarOps op.2 x) ≤ 2*(q+1)^m := by
    have h (x : Word q m) : scalarOps op.2 x ≤ 2 := by
      cases op.2 <;> simp [scalarOps] <;> split <;> omega
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => h x)
    simpa [Word,Nat.mul_comm,Fintype.card_fun] using hh
  have aux (l : Code m) : (l.map (fun op => ∑ x : Word q m,scalarOps op.2 x)).sum ≤
      l.length*(2*(q+1)^m) := by
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [Nat.succ_mul l.length]; have := opbound t; omega
  calc
    _ ≤ _ := aux (program m)
    _ ≤ (6*(m+1)^2)*(2*(q+1)^m) := Nat.mul_le_mul_right _ (instruction_count m)
    _ = _ := by ring

theorem storage_bound (q m : ℕ) : capacity q m ≤ 9*(m+1)*(q+1)^m := by
  unfold capacity
  nlinarith [Nat.one_le_pow m (q+1) (by omega),Nat.zero_le (m*(q+1)^m)]

end ColoredRegisterSchedule
