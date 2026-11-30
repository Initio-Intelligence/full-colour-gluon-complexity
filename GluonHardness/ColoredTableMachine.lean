import GluonHardness.ColoredCoordinatePasses

/-! A table register occupies one field element per colored word. Each instruction
scans the word addresses into a single spare table, then replaces its destination.
The four instruction forms require at most two scalar field operations per address. -/
namespace ColoredTableMachine
open ColoredArrayConvolution ColoredRankedConvolution ColoredTransformTable ColoredCoordinatePasses
variable {R : Type} [Zero R] [Add R] [Sub R] [Mul R] {q m : ℕ}

inductive Slot (m : ℕ)
  | input (side : Bool)
  | rank (side : Bool) (i : Fin (m+1))
  | accumulator
  | output
  deriving DecidableEq, Fintype

structure Memory (R : Type) (q m : ℕ) where
  input : Bool → Table R q m
  left : Vector (Table R q m) (m+1)
  right : Vector (Table R q m) (m+1)
  accumulator : Table R q m
  output : Table R q m

def fetch (b : Memory R q m) : Slot m → Table R q m
  | .input s => b.input s
  | .rank false i => b.left.get i
  | .rank true i => b.right.get i
  | .accumulator => b.accumulator
  | .output => b.output

def store (b : Memory R q m) (s : Slot m) (v : Table R q m) : Memory R q m :=
  match s with
  | .input side => { b with input := Function.update b.input side v }
  | .rank false i => { b with left := b.left.set i.val v i.isLt }
  | .rank true i => { b with right := b.right.set i.val v i.isLt }
  | .accumulator => { b with accumulator := v }
  | .output => { b with output := v }

private theorem get_eq {A : Type} {n : ℕ} (v : Vector A n) (i : Fin n) : v.get i=v[i.val] := rfl

@[simp] theorem fetch_same (b : Memory R q m) (s : Slot m) (v : Table R q m) : fetch (store b s v) s=v := by
  cases s with
  | input s => simp [store,fetch]
  | rank s i => cases s <;> simp [store,fetch,get_eq]
  | accumulator => rfl
  | output => rfl

theorem fetch_other (b : Memory R q m) {s t : Slot m} (h : s≠t) (v : Table R q m) :
    fetch (store b s v) t=fetch b t := by
  cases s with
  | input s =>
    cases t with
    | input t => simpa [fetch,store] using Function.update_of_ne (show t≠s from fun e => h (e ▸ rfl)) v b.input
    | rank s i => cases s <;> rfl
    | accumulator | output => rfl
  | rank s i =>
    cases t with
    | rank t j =>
      cases s <;> cases t <;> simp [fetch,store,get_eq] at * <;>
        rw [Vector.getElem_set_ne] <;> omega
    | input t => cases s <;> rfl
    | accumulator | output => cases s <;> rfl
  | accumulator =>
    cases t with
    | rank t j => cases t <;> rfl
    | input t | output => rfl
    | accumulator => exact (h rfl).elim
  | output =>
    cases t with
    | rank t j => cases t <;> rfl
    | input t | accumulator => rfl
    | output => exact (h rfl).elim

inductive Instruction (m : ℕ)
  | zero
  | mask (s : Slot m) (k : Fin (m+1))
  | coordinate (s : Slot m) (i : Fin m) (inverse : Bool)
  | productAdd (i j : Fin (m+1))
  | selectRank (k : Fin (m+1))

def cell (b : Memory R q m) : Instruction m → Word q m → R
  | .zero, _ => 0
  | .mask s k, x => if (support x).card=k.val then read m (fetch b s) x else 0
  | .coordinate s i inv, x => if inv then pass (·-·) i (read m (fetch b s)) x
    else pass (·+·) i (read m (fetch b s)) x
  | .productAdd i j, x => read m b.accumulator x +
    read m (b.left.get i) x * read m (b.right.get j) x
  | .selectRank k, x => if (support x).card=k.val then read m b.accumulator x else read m b.output x

def write (s : Slot m) (op : Instruction m) (b : Memory R q m) : Memory R q m :=
  store b s (tabulate q m (cell b op))

@[simp] theorem read_write (s : Slot m) (op : Instruction m) (b : Memory R q m) (x : Word q m) :
    read m (fetch (write s op b) s) x = cell b op x := by simp [write]

def coordinates (s : Slot m) (inv : Bool) (l : List (Fin m)) (b : Memory R q m) :=
  l.foldl (fun t i => write s (.coordinate s i inv) t) b

theorem coordinate_result (s : Slot m) (inv : Bool) (l : List (Fin m)) (b : Memory R q m) :
    read m (fetch (coordinates s inv l b) s) =
      loop (if inv then (·-·) else (·+·)) l (read m (fetch b s)) := by
  induction l generalizing b with
  | nil => rfl
  | cons i l ih =>
    change read m (fetch (coordinates _ _ l (write _ _ b)) s) = _
    rw [ih]
    change loop _ l _ = loop _ l (pass _ _ _)
    apply congrArg (loop _ l)
    funext x
    rw [read_write]
    cases inv <;> rfl

theorem coordinate_frame {s t : Slot m} (hne : s≠t) (inv : Bool) (l : List (Fin m)) (b : Memory R q m) :
    fetch (coordinates s inv l b) t=fetch b t := by
  induction l generalizing b with
  | nil => rfl
  | cons i l ih => exact (ih _).trans (fetch_other _ hne _)

def transform (s : Slot m) (inv : Bool) (b : Memory R q m) :=
  coordinates s inv (if inv then (order m).reverse else order m) b

theorem forward_result (s : Slot m) (b : Memory R q m) :
    fetch (transform s false b) s=(zeta m (fetch b s)).result := by
  apply read_injective m
  exact (coordinate_result s false (order m) b).trans (forward ..)

theorem inverse_result (s : Slot m) (b : Memory R q m) :
    fetch (transform s true b) s=(invert m (fetch b s)).result := by
  apply read_injective m
  exact (coordinate_result s true (order m).reverse b).trans (backward ..)

/-- Count the physical field cells for the register bank, one synchronous
destination buffer and the two scalar temporaries of a multiply-accumulate.
Addresses, instruction counters and scalar-operation counters are integers. -/
def capacity (q m : ℕ) := (2*(m+1)+5)*(q+1)^m+2

private def slotEquiv (m : ℕ) : Slot m ≃ (Bool ⊕ (Bool × Fin (m+1))) ⊕ Bool where
  toFun
    | .input s => .inl (.inl s)
    | .rank s i => .inl (.inr (s,i))
    | .accumulator => .inr false
    | .output => .inr true
  invFun
    | .inl (.inl s) => .input s
    | .inl (.inr (s,i)) => .rank s i
    | .inr false => .accumulator
    | .inr true => .output
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with ((s|⟨s,i⟩)|s) <;> cases s <;> rfl

theorem fixed_storage (q m : ℕ) :
    (Fintype.card (Slot m)+1)*Fintype.card (Word q m)+2=capacity q m := by
  rw [Fintype.card_congr (slotEquiv m)]
  simp [Word,capacity,Fintype.card_fun]
  ring

end ColoredTableMachine
