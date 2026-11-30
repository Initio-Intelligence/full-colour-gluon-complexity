import GluonHardness.ColoredRankedConvolution

/-! Dense colored tables. The head coordinate has one absent branch and q
present branches. Every leaf of a pointwise pass performs one ring operation.
The absent subtree is computed once and shared by its q siblings. -/
namespace ColoredTransformTable
open scoped BigOperators

variable {R : Type} {q : ℕ}

def Table (R : Type) (q : ℕ) : ℕ → Type
  | 0 => R
  | m+1 => Table R q m × Vector (Table R q m) q

@[local simp] private theorem get_eq {α : Type*} {n : ℕ} (xs : Vector α n) (i : Fin n) :
    xs.get i = xs[i.val] := rfl

structure Run (α : Type) where
  result : α
  operations : ℕ

private def node {m : ℕ} (zero : Run (Table R q m)) (xs : Vector (Run (Table R q m)) q) :
    Run (Table R q (m+1)) :=
  ⟨(zero.result, xs.map Run.result), zero.operations + ∑ i : Fin q, (xs.get i).operations⟩

def zip (op : R → R → R) : (m : ℕ) → Table R q m → Table R q m → Run (Table R q m)
  | 0, a, b => ⟨op a b, 1⟩
  | m+1, a, b => node (zip op m a.1 b.1)
      (Vector.ofFn fun i => zip op m (a.2.get i) (b.2.get i))

theorem zip_operations (op : R → R → R) (m : ℕ) (a b : Table R q m) :
    (zip op m a b).operations = (q+1)^m := by
  induction m with
  | zero => simp [zip]
  | succ m ih => simp [zip, node, ih, pow_succ]; ring

def zeta [Add R] : (m : ℕ) → Table R q m → Run (Table R q m)
  | 0, a => ⟨a,0⟩
  | m+1, a =>
    let z := zeta m a.1
    node z (a.2.map (fun t =>
      let y := zeta m t
      let joined := zip (·+·) m y.result z.result
      ⟨joined.result, y.operations + joined.operations⟩))

def invert [Sub R] : (m : ℕ) → Table R q m → Run (Table R q m)
  | 0, a => ⟨a,0⟩
  | m+1, a => node (invert m a.1) (a.2.map (fun t =>
    let sub := zip (·-·) m t a.1
    let y := invert m sub.result
    ⟨y.result, sub.operations + y.operations⟩))

/-- Addition count for a full forward pass or subtraction count for its inverse. -/
def cost (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => (q+1)*cost q m + q*(q+1)^m

theorem cost_succ (q m : ℕ) : cost q (m+1) = (m+1)*q*(q+1)^m := by
  induction m with
  | zero => simp [cost]
  | succ m ih => rw [cost,ih,pow_succ]; ring

theorem zeta_operations [Add R] (m : ℕ) (a : Table R q m) :
    (zeta m a).operations = cost q m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [zeta, node, ih, zip_operations, cost]; ring

theorem invert_operations [Sub R] (m : ℕ) (a : Table R q m) :
    (invert m a).operations = cost q m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [invert, node, ih, zip_operations, cost]; ring

def read : (m : ℕ) → Table R q m → (Fin m → Option (Fin q)) → R
  | 0, a, _ => a
  | m+1, a, x =>
    let branch := match x 0 with
      | none => a.1
      | some i => a.2.get i
    read m branch (fun i => x i.succ)

theorem read_injective (m : ℕ) : Function.Injective (@read R q m) := by
  induction m with
  | zero =>
    intro a b h
    exact congrFun h (fun i => Fin.elim0 i)
  | succ m ih =>
    rintro ⟨a,A⟩ ⟨b,B⟩ h
    apply Prod.ext
    · apply ih; funext x
      simpa [read] using congrFun h (Fin.cons none x)
    · apply Vector.ext
      intro i hi
      apply ih; funext x
      simpa [read] using congrFun h (Fin.cons (some ⟨i,hi⟩) x)

theorem read_zip (op : R → R → R) (m : ℕ) (a b : Table R q m) (x : Fin m → Option (Fin q)) :
    read m (zip op m a b).result x = op (read m a x) (read m b x) := by
  induction m with
  | zero => rfl
  | succ m ih => cases hh : x 0 <;> simp [read,zip,node,hh,ih]

private theorem zip_cancel [AddGroup R] (m : ℕ) (a b : Table R q m) :
    (zip (·-·) m (zip (·+·) m a b).result b).result = a := by
  apply read_injective
  funext x
  simp [read_zip]

theorem invert_zeta [AddGroup R] (m : ℕ) (a : Table R q m) :
    (invert m (zeta m a).result).result = a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    apply Prod.ext
    · exact ih a.1
    · apply Vector.ext
      intro i hi
      simp [invert,zeta,node,zip_cancel,ih]

open ColoredRankedConvolution

private theorem below_cons {m : ℕ} (a b : Option (Fin q)) (x y : Fin m → Option (Fin q)) :
    below (Fin.cons a x) (Fin.cons b y) ↔ (a=none ∨ a=b) ∧ below x y := by
  constructor
  · intro h
    exact ⟨by simpa using h 0, fun i => by simpa using h i.succ⟩
  · rintro ⟨h0,ht⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h0
    · simpa using ht j

noncomputable def lowerSum [AddCommMonoid R] {m : ℕ} (x : Fin m → Option (Fin q))
    (f : (Fin m → Option (Fin q)) → R) : R := by
  classical
  exact ∑ y, if below y x then f y else 0

private theorem lowerSum_cons [AddCommMonoid R] {m : ℕ} (b : Option (Fin q))
    (x : Fin m → Option (Fin q)) (f : (Fin (m+1) → Option (Fin q)) → R) :
    lowerSum (Fin.cons b x) f =
      lowerSum x (fun y => f (Fin.cons none y)) +
        (match b with | none => 0 | some i => lowerSum x (fun y => f (Fin.cons (some i) y))) := by
  classical
  unfold lowerSum
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Option (Fin q))).sum_comp,
    Fintype.sum_prod_type]
  change (∑ z : Option (Fin q), ∑ t : Fin m → Option (Fin q),
    if below (Fin.cons z t) (Fin.cons b x) then f (Fin.cons z t) else 0) = _
  simp only [below_cons, Fintype.sum_option]
  cases b with
  | none => simp
  | some j =>
    simp only [true_or, true_and, reduceCtorEq, Option.some.injEq, false_or, ite_and]
    simp [← Finset.ite_sum_zero]

theorem read_zeta [AddCommMonoid R] (m : ℕ) (a : Table R q m) (x : Fin m → Option (Fin q)) :
    read m (zeta m a).result x = lowerSum x (read m a) := by
  induction m with
  | zero =>
    classical
    have h (y : Fin 0 → Option (Fin q)) : below y x := fun i => Fin.elim0 i
    change (a : R) = lowerSum (R := R) x (fun _ => (a : R))
    simp only [lowerSum, h, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_nsmul]
    exact (if_pos trivial).symm
  | succ m ih =>
    obtain ⟨⟨b,t⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (m+1) => Option (Fin q))).surjective x
    change read (m+1) (zeta (m+1) a).result (Fin.cons b t) = _
    rw [show (Fin.consEquiv (fun _ : Fin (m+1) => Option (Fin q))) (b,t) = Fin.cons b t by rfl,
        lowerSum_cons]
    cases b <;> simp [read, zeta, node, read_zip, ih, add_comm]

theorem zeta_invert [AddGroup R] (m : ℕ) (a : Table R q m) :
    (ColoredTransformTable.zeta m (invert m a).result).result = a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    apply Prod.ext
    · exact ih a.1
    · apply Vector.ext
      intro i hi
      simp [invert,ColoredTransformTable.zeta,node,ih]
      apply read_injective
      funext x
      simp [read_zip]

#print axioms read_zeta
#print axioms cost_succ
#print axioms zeta_operations
#print axioms invert_operations
#print axioms invert_zeta
end ColoredTransformTable
