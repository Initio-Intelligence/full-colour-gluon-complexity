import GluonHardness.VertexArrayProgram

/-! Rank-by-rank scalar-array program. Each rank materializes every color/Lorentz
component before passing the bank to the next rank. The final numerator is evaluated
separately, so the full root never receives an inverse propagator. -/
namespace Color.RankArrayProgram
open ColoredTransformTable ColoredArrayConvolution ColoredRankedConvolution
open SeparableTreeVertices VertexArrayProgram
variable {R : Type} [CommRing R] {q m : ℕ}

abbrev Bank (A : Type) := Vector (Vector A 4) 8
def make {A : Type} (f : Component → A) : Bank A :=
  Vector.ofFn fun a => Vector.ofFn fun μ => f (a,μ)
def get {A : Type} (b : Bank A) (i : Component) := (b[i.1.val])[i.2.val]
@[simp] theorem get_make {A : Type} (f : Component → A) (i : Component) :
    get (make f) i = f i := by simp [make,get]

def materialize (f : Component → ArrayRun R q m) : Run (Bank (Table R q m)) :=
  let b := make f
  ⟨make (fun i => (get b i).result), ∑ i : Component, (get b i).operations⟩

@[simp] theorem get_result (f : Component → ArrayRun R q m) (i : Component) :
    get (materialize f).result i = (f i).result := by simp [materialize]

theorem materialize_operations (f : Component → ArrayRun R q m) {K : ℕ}
    (h : ∀ i,(f i).operations ≤ K) : (materialize f).operations ≤ 32*K := by
  simp only [materialize,get_make]
  simpa [Component] using Finset.sum_le_sum (s := (Finset.univ : Finset Component)) (fun i _ => h i)

structure Data (R : Type) (q m : ℕ) where
  weights : Coefficients R q m
  half : R
  sixth : R
  propagator : Table R q m
  singleton : Bank (Table R q m)

def constant (a : R) : ArrayRun R q m := input (tabulate q m fun _ => a)

def numerator {S : Type} [Zero S] [Add S] [Mul S] [Sub S] (d : Data S q m) (J : Bank (Table S q m)) (o : Component) : ArrayRun S q m :=
  point (·+·) (point (·*·) (constant d.half) (cubic d.weights (get J) o))
    (point (·*·) (constant d.sixth) (quartic d.weights (get J) o))

def update {S : Type} [Zero S] [Add S] [Mul S] [Sub S] (d : Data S q m) (k : ℕ) (J : Bank (Table S q m)) (o : Component) : ArrayRun S q m :=
  let n := numerator d J o
  let t := point (·*·) (input d.propagator) n
  ⟨tabulate q m (fun x => if (support x).card=k then read m t.result x else read m (get J o) x),
    t.operations⟩

/-- Input rank one is supplied explicitly; iteration number t extends it to rank t+1. -/
def iterate {S : Type} [Zero S] [Add S] [Mul S] [Sub S] (d : Data S q m) : ℕ → Run (Bank (Table S q m))
  | 0 => ⟨d.singleton,0⟩
  | t+1 =>
    let old := iterate d t
    let next := materialize (update d (t+2) old.result)
    ⟨next.result,old.operations+next.operations⟩

def amputate {S : Type} [Zero S] [Add S] [Mul S] [Sub S] (d : Data S q m) (t : ℕ) : Run (Bank (Table S q m)) :=
  let old := iterate d t
  let out := materialize (numerator d old.result)
  ⟨out.result,old.operations+out.operations⟩

theorem numerator_operations (d : Data R q m) (J : Bank (Table R q m)) (o : Component) :
    (numerator d J o).operations ≤ 426003*(m+1)^2*(q+1)^m := by
  have hn : (q+1)^m ≤ (m+1)^2*(q+1)^m := Nat.le_mul_of_pos_left _ (by positivity)
  have h₁ := cubic_operations d.weights (get J) o
  have h₂ := quartic_operations d.weights (get J) o
  simp only [numerator,point_operations,constant,input,Nat.zero_add,Nat.mul_assoc] at *
  omega

theorem iterate_operations (d : Data R q m) (t : ℕ) :
    (iterate d t).operations ≤ t*(32*426004*((m+1)^2*(q+1)^m)) := by
  induction t with
  | zero => simp [iterate]
  | succ t ih =>
    have hn : (q+1)^m ≤ (m+1)^2*(q+1)^m := Nat.le_mul_of_pos_left _ (by positivity)
    have h (i : Component) := numerator_operations d (iterate d t).result i
    have hu (i : Component) : (update d (t+2) (iterate d t).result i).operations ≤
        426004*((m+1)^2*(q+1)^m) := by
      simp only [update,point_operations,input,Nat.zero_add]
      have := h i
      simp only [Nat.mul_assoc] at *
      omega
    have hm := materialize_operations _ hu
    change (iterate d t).operations + (materialize _).operations ≤ _
    rw [Nat.succ_mul t]
    simp only [Nat.mul_assoc] at *
    omega

theorem amputate_operations (d : Data R q m) (t : ℕ) :
    (amputate d t).operations ≤ (t+1)*(32*426004*((m+1)^2*(q+1)^m)) := by
  have h := iterate_operations d t
  have hn := materialize_operations _ (numerator_operations d (iterate d t).result)
  change (iterate d t).operations + (materialize _).operations ≤ _
  rw [Nat.succ_mul t]
  simp only [Nat.mul_assoc] at *
  omega

end Color.RankArrayProgram
