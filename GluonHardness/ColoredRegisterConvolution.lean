import GluonHardness.ColoredTableMachine

/-! Ranked convolution on two fixed rank banks, an accumulator and an output
table. Intermediate degrees are inverted and copied out before the accumulator
is reused. -/
namespace ColoredRegisterConvolution
open ColoredArrayConvolution ColoredCoordinatePasses ColoredRankedConvolution
open ColoredTableMachine ColoredTransformTable
variable {q m : ℕ} {R : Type} [Zero R] [Add R] [Sub R] [Mul R]
abbrev Key (m : ℕ) := Bool × Fin (m+1)

def initial (a b : Table R q m) : Memory R q m :=
  let z := tabulate q m fun _ => (0:R)
  ⟨(fun s => if s then b else a),Vector.replicate (m+1) z,Vector.replicate (m+1) z,z,z⟩

def loadRank (t : Key m) (b : Memory R q m) :=
  let slot := Slot.rank t.1 t.2
  transform slot false (write slot (.mask (.input t.1) t.2) b)

def prepare : List (Key m) → Memory R q m → Memory R q m
  | [], b => b
  | t::l, b => loadRank t (prepare l b)

private theorem geq {A : Type} {n : ℕ} (v : Vector A n) (i : Fin n) : v.get i=v[i.val] := rfl

private theorem load_result (t : Key m) (b : Memory R q m) :
    fetch (loadRank t b) (.rank t.1 t.2) = ((ranks (fetch b (.input t.1))).get t.2).result := by
  simp only [loadRank,forward_result,write,fetch_same,ranks,geq,Vector.getElem_ofFn]
  rfl

private theorem load_frame (t : Key m) (b : Memory R q m) (s : Slot m) (hs : Slot.rank t.1 t.2 ≠ s) :
    fetch (loadRank t b) s=fetch b s :=
  (coordinate_frame hs _ _ _).trans (fetch_other _ hs _)

private theorem prepare_inputs (l : List (Key m)) (b : Memory R q m) (s : Bool) :
    fetch (prepare l b) (.input s)=fetch b (.input s) := by
  induction l with
  | nil => rfl
  | cons t l ih => exact (load_frame _ _ _ (by intro eq; cases eq)).trans ih

theorem prepared (l : List (Key m)) (b : Memory R q m) (t : Key m) :
    fetch (prepare l b) (.rank t.1 t.2) =
      if t∈l then ((ranks (fetch b (.input t.1))).get t.2).result else fetch b (.rank t.1 t.2) := by
  induction l with
  | nil => simp [prepare]
  | cons u l ih =>
    by_cases h : t=u
    · subst u; simp [prepare,load_result,prepare_inputs]
    · have h' : Slot.rank u.1 u.2 ≠ Slot.rank t.1 t.2 := by
        intro eq; injection eq with ha hb; exact h (Prod.ext ha.symm hb.symm)
      simp [prepare,load_frame _ _ _ h',h,ih]

def keys (m : ℕ) : List (Key m) :=
  (List.ofFn fun i => (false,i)) ++ (List.ofFn fun i => (true,i))

theorem mem_keys (t : Key m) : t∈keys m := by
  rcases t with ⟨s,i⟩; cases s <;> simp [keys,List.mem_ofFn] <;> tauto

private def idx (m i : ℕ) : Fin (m+1) := ⟨i%(m+1),Nat.mod_lt _ (by omega)⟩

def accumulate (k : ℕ) : ℕ → Memory R q m → Memory R q m
  | 0,b => write .accumulator .zero b
  | i+1,b => write .accumulator (.productAdd (idx m i) (idx m (k-i))) (accumulate k i b)

private theorem acc_frame (k i : ℕ) (b : Memory R q m) {s : Slot m} (hs : Slot.accumulator≠s) :
    fetch (accumulate k i b) s=fetch b s := by
  induction i with
  | zero => exact fetch_other _ hs _
  | succ i ih => exact (fetch_other _ hs _).trans ih

def ready (b : Memory R q m) (A B : RankedTables R q m) : Prop :=
  (∀ i,fetch b (.rank false i)=(A.get i).result) ∧ (∀ i,fetch b (.rank true i)=(B.get i).result)

private theorem acc_result (b : Memory R q m) (A B : RankedTables R q m) (h : ready b A B) (k i : ℕ) :
    (accumulate k i b).accumulator=(products A B k i).result := by
  induction i with
  | zero => rfl
  | succ i ih =>
    apply read_injective m; funext x
    change read m (fetch (write .accumulator _ (accumulate k i b)) .accumulator) x = _
    rw [read_write]
    simp only [cell,products,read_zip]
    rw [ih]
    have l := (acc_frame k i b (s := .rank false (idx m i)) (by intro eq; cases eq)).trans (h.1 _)
    have r := (acc_frame k i b (s := .rank true (idx m (k-i))) (by intro eq; cases eq)).trans (h.2 _)
    simp only [fetch] at l r
    rw [l,r]; rfl

def finishRank (k : Fin (m+1)) (b : Memory R q m) :=
  write .output (.selectRank k) (transform .accumulator true (accumulate k.val (k.val+1) b))

private theorem finish_frame (k : Fin (m+1)) (b : Memory R q m) (s : Bool) (i : Fin (m+1)) :
    fetch (finishRank k b) (.rank s i)=fetch b (.rank s i) :=
  (fetch_other _ (show Slot.output≠Slot.rank s i by intro eq; cases eq) _).trans
    ((coordinate_frame (show Slot.accumulator≠Slot.rank s i by intro eq; cases eq) _ _ _).trans
      (acc_frame _ _ _ (by intro eq; cases eq)))

private theorem finish_value (k : Fin (m+1)) (b : Memory R q m) (A B : RankedTables R q m)
    (h : ready b A B) (x : Word q m) : read m (finishRank k b).output x =
      if (support x).card=k.val then read m (unrank A B k).result x else read m b.output x := by
  let st := transform .accumulator true (accumulate k.val (k.val+1) b)
  change read m (fetch (write .output (.selectRank k) st) .output) x = _
  rw [read_write]
  change (if (support x).card=k.val then read m st.accumulator x else read m st.output x) = _
  split_ifs with hh
  · change read m (fetch (transform .accumulator true _) .accumulator) x = _
    rw [inverse_result]
    simp only [fetch,acc_result _ A B h,unrank]
  · have z := (coordinate_frame (show (Slot.accumulator : Slot m)≠.output by intro eq; cases eq) true
      (order m).reverse (accumulate k.val (k.val+1) b)).trans (acc_frame _ _ _ (by intro eq; cases eq))
    exact congrArg (fun a => read m a x) z

def finish : List (Fin (m+1)) → Memory R q m → Memory R q m
  | [], b => b
  | k::l,b => finishRank k (finish l b)

private theorem still_ready (l : List (Fin (m+1))) (b : Memory R q m)
    {A B : RankedTables R q m} (h : ready b A B) : ready (finish l b) A B := by
  induction l with
  | nil => exact h
  | cons k l ih => exact ⟨fun i => (finish_frame k _ _ i).trans (ih.1 i),
      fun i => (finish_frame k _ _ i).trans (ih.2 i)⟩

private theorem finish_at (l : List (Fin (m+1))) (b : Memory R q m)
    {A B : RankedTables R q m} (h : ready b A B) (x : Word q m) (j : Fin (m+1))
    (hj : j.val=(support x).card) (hm : j∈l) :
    read m (finish l b).output x=read m (unrank A B j).result x := by
  induction l with
  | nil => simp at hm
  | cons k l ih =>
    rw [finish,finish_value k _ _ _ (still_ready l b h)]
    by_cases hh : j=k
    · subst k; simp [hj]
    · rw [if_neg (fun he => hh (Fin.ext (hj.trans he)))]
      exact ih ((List.mem_cons.mp hm).resolve_left hh)

def run (a b : Table R q m) : Table R q m :=
  (finish (List.finRange (m+1)) (prepare (keys m) (initial a b))).output

theorem run_correct (a b : Table R q m) : run a b = (convolution a b).result := by
  apply read_injective m
  funext x
  let j : Fin (m+1) := ⟨(support x).card,Nat.lt_succ_of_le (by simpa using (support x).card_le_univ)⟩
  have h : ready (prepare (keys m) (initial a b)) (ranks a) (ranks b) := by
    constructor
    · intro i; simpa [mem_keys,initial,fetch] using prepared (keys m) (initial a b) (false,i)
    · intro i; simpa [mem_keys,initial,fetch] using prepared (keys m) (initial a b) (true,i)
  have eqv := finish_at (List.finRange (m+1)) _ h x j rfl (List.mem_finRange j)
  simp only [convolution,read_tabulate,geq,Vector.getElem_ofFn]
  exact eqv

end ColoredRegisterConvolution
