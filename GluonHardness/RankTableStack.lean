import GluonHardness.ColoredRegisterSchedule
import GluonHardness.RankArrayProgram

/-! A sequential stack machine for a rank numerator. Values on the stack are
dense scalar tables. A convolution reuses the same ranked-register workspace
for every call. Instructions and addresses carry no field elements. -/
namespace Color.RankTableStack
open ColoredTransformTable ColoredArrayConvolution ColoredRankedConvolution SeparableTreeVertices
open RankArrayProgram VertexArrayProgram ColoredRegisterSchedule ColoredRegisterConvolution
variable {R : Type} [Zero R] [Add R] [Sub R] [Mul R] {q m : ℕ}

inductive Input
  | zero | half | sixth | propagator
  | current (i : Component)
  | left (o i j : Component)
  | right (o i j : Component)
  | contact (o i j k : Component)

def load (d : Data R q m) (b : Bank (Table R q m)) : Input → Table R q m
  | .zero => tabulate q m (fun _ => 0)
  | .half => tabulate q m (fun _ => d.half)
  | .sixth => tabulate q m (fun _ => d.sixth)
  | .propagator => d.propagator
  | .current i => get b i
  | .left o i j => d.weights.left o i j
  | .right o i j => d.weights.right o i j
  | .contact o i j k => d.weights.four o i j k

inductive Op | add | mul | conv | select (k : ℕ)
inductive Term | input (i : Input) | apply (op : Op) (left right : Term)
inductive Cmd | push (i : Input) | apply (op : Op)

def applyTable (op : Op) (a b : Table R q m) : Table R q m :=
  match op with
  | .add => (zip (·+·) m a b).result
  | .mul => (zip (·*·) m a b).result
  | .conv => (execute (program m) (initial a b)).output
  | .select k => tabulate q m fun x => if (support x).card=k then read m a x else read m b x

def eval (env : Input → Table R q m) : Term → Table R q m
  | .input i => env i
  | .apply op x y => applyTable op (eval env x) (eval env y)

def compile : Term → List Cmd
  | .input i => [.push i]
  | .apply op x y => compile x ++ compile y ++ [.apply op]

def step (env : Input → Table R q m) : Cmd → List (Table R q m) → List (Table R q m)
  | .push i,s => env i::s
  | .apply op,y::x::s => applyTable op x y::s
  | .apply _,s => s

def run (env : Input → Table R q m) (code : List Cmd) (s : List (Table R q m)) :=
  code.foldl (fun a i => step env i a) s

theorem compile_correct (env : Input → Table R q m) (t : Term) (s) :
    run env (compile t) s=eval env t::s := by
  induction t generalizing s with
  | input => rfl
  | apply op x y ihx ihy => simp only [compile,run,List.foldl_append] at *; rw [ihx,ihy]; rfl

def stepWork (q m : ℕ) : Cmd → ℕ
  | .push _ | .apply (.select _) => 0
  | .apply .add | .apply .mul => (q+1)^m
  | .apply .conv => ((program m).map (fun op => ∑ x : Word q m,scalarOps op.2 x)).sum

theorem work (code : List Cmd) :
    (code.map (stepWork q m)).sum ≤ code.length*(12*(m+1)^2*(q+1)^m) := by
  have single (i : Cmd) : stepWork q m i ≤ 12*(m+1)^2*(q+1)^m := by
    cases i with
    | push => exact Nat.zero_le _
    | apply op => cases op <;> first | exact scalar_work _ _ | exact Nat.zero_le _
                                     | exact Nat.le_mul_of_pos_left _ (by positivity)
  induction code with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    exact (Nat.add_le_add (single i) ih).trans_eq (by ring)

theorem step_length (env : Input → Table R q m) (i : Cmd) (s) : (step env i s).length≤s.length+1 := by
  cases i with
  | push => rfl
  | apply op => cases s with
    | nil => simp [step]
    | cons a s => cases s <;> simp [step]

theorem stack_length (env : Input → Table R q m) (code : List Cmd) (s) :
    (run env code s).length≤s.length+code.length := by
  induction code generalizing s with
  | nil => simp [run]
  | cons i l ih =>
    change (run env l (step env i s)).length≤_
    have := ih (step env i s); have := step_length env i s
    simp only [List.length_cons]; omega

/-- At any program before the current stack, a spare output table, and the
convolution workspace fit this bound. Persistent data banks are counted separately. -/
theorem live (env : Input → Table R q m) (before after : List Cmd) :
    ((run env before []).length+1)*(q+1)^m + ColoredTableMachine.capacity q m ≤
    ((before++after).length+10)*(m+1)*(q+1)^m := by
  have hs := stack_length env before []
  have hc := storage_bound q m
  simp only [List.length_nil,Nat.zero_add,List.length_append] at *
  calc
    _ ≤ (before.length+1)*(q+1)^m + 9*(m+1)*(q+1)^m := by gcongr
    _ ≤ _ := by
      rw [←Nat.add_mul]
      apply Nat.mul_le_mul_right
      nlinarith

end Color.RankTableStack
