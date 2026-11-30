import GluonHardness.VertexArrayProgram

/-! Semantics of the dense rank-stage program, evaluated at an arbitrary colored
word. The two arrays carrying momentum weights depend on their own child only. -/
noncomputable section
namespace Color.VertexArraySemantics
open FourGluonSeed TreePartitions TreePartitionRefinement TreeAmplitudeModel OrderedArrayCuts
open SeparableTreeVertices ColoredArrayConvolution ColoredRankedConvolution ColoredTransformTable
open VertexArrayProgram
variable {q m : ℕ}

def weights (q : ℕ) (p : Fin m → R4) : Coefficients ℝ q m where
  left o i j := tabulate q m fun x => leftWeight o i j (subsetMomentum p (support x))
  right o i j := tabulate q m fun x => rightWeight o i j (subsetMomentum p (support x))
  four o i j k := tabulate q m fun _ => contact o i j k

def current (J : Component → Table ℝ q m) (x : Word q m) (s : SetOfLegs m) : Current :=
  fun a μ => projected (J (a,μ)) x s

private theorem mul_nonempty (t u : Table ℝ q m) (hu : NonemptyTable u) :
    NonemptyTable (point (·*·) (input t) (input u)).result := by
  unfold NonemptyTable at *
  rw [read_point]
  change _ * read m u (fun _ => none) = 0
  rw [hu,mul_zero]

private theorem read_mul (w t : Table ℝ q m) (x : Word q m) (s : SetOfLegs m) :
    projected (point (·*·) (input w) (input t)).result x s =
      projected w x s * projected t x s := read_point ..

private theorem subset_first {s : SetOfLegs m} (P : OrderedBinaryPartition s) :
    P.val.1 ⊆ s := Finset.subset_union_left.trans (le_of_eq P.property.2.2.2)
private theorem subset_second {s : SetOfLegs m} (P : OrderedBinaryPartition s) :
    P.val.2 ⊆ s := Finset.subset_union_right.trans (le_of_eq P.property.2.2.2)

private theorem cubic_term (p : Fin m → R4) (J : Component → Table ℝ q m)
    (hJ : ∀ i,NonemptyTable (J i)) (x : Word q m) {s : SetOfLegs m}
    (hs : s ⊆ support x) (o i j : Component) :
    projected (point (·+·)
      (convolve (point (·*·) (input ((weights q p).left o i j)) (input (J i))) (input (J j)))
      (convolve (input (J i)) (point (·*·) (input ((weights q p).right o i j)) (input (J j))))).result x s =
      ∑ P : OrderedBinaryPartition s,
        (leftWeight o i j (subsetMomentum p P.val.1) * coord (current J x P.val.1) i *
          coord (current J x P.val.2) j +
        coord (current J x P.val.1) i * (rightWeight o i j (subsetMomentum p P.val.2) *
          coord (current J x P.val.2) j)) := by
  unfold projected
  rw [read_point]
  change projected (convolution _ _).result x s + projected (convolution _ _).result x s = _
  have h₁ := binary_cut _ (J j) (mul_nonempty ((weights q p).left o i j) (J i) (hJ i)) (hJ j) x hs
  have h₂ := binary_cut (J i) _ (hJ i) (mul_nonempty ((weights q p).right o i j) (J j) (hJ j)) x hs
  rw [show (input (J i)).result = J i from rfl, show (input (J j)).result = J j from rfl, h₁,h₂, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro P _
  simp only [weights,coord,current,projected,read_point,input,read_tabulate,
    support_restriction _ ((subset_first P).trans hs),support_restriction _ ((subset_second P).trans hs)]

private theorem projected_sigma (f : Component → ArrayRun ℝ q m) (x : Word q m) (s : SetOfLegs m) :
    projected (sigma f).result x s = ∑ i, projected (f i).result x s := read_sigma ..

private theorem move_cut (s : SetOfLegs m) (f : Component → OrderedBinaryPartition s → ℝ) :
    (∑ i,∑ P,f i P) = ∑ P,∑ i,f i P := Finset.sum_comm

theorem cubic_array (p : Fin m → R4) (J : Component → Table ℝ q m)
    (hJ : ∀ i,NonemptyTable (J i)) (x : Word q m) {s : SetOfLegs m}
    (hs : s ⊆ support x) (o : Component) :
    projected (VertexArrayProgram.cubic (weights q p) J o).result x s =
      ∑ P : OrderedBinaryPartition s, coord (OrderedTreeConvolution.binary p
        (current J x) P.val.1 P.val.2) o := by
  unfold VertexArrayProgram.cubic
  simp only [projected_sigma, cubic_term p J hJ x hs o]
  simp_rw [move_cut s]
  apply Finset.sum_congr rfl
  intro P _
  exact (SeparableTreeVertices.cubic ..).symm

private theorem quartic_term (p : Fin m → R4) (J : Component → Table ℝ q m)
    (hJ : ∀ i,NonemptyTable (J i)) (x : Word q m) {s : SetOfLegs m} (hs : s ⊆ support x)
    (o i j k : Component) :
    projected (point (·*·) (input ((weights q p).four o i j k))
      (convolve (convolve (input (J i)) (input (J j))) (input (J k)))).result x s =
      ∑ P : OrderedBinaryPartition s, ∑ Q : OrderedBinaryPartition P.val.1,
        contact o i j k * (coord (current J x Q.val.1) i * coord (current J x Q.val.2) j *
          coord (current J x P.val.2) k) := by
  unfold projected
  rw [read_point]
  change read m (tabulate q m (fun _ => contact o i j k)) _ *
    projected (convolution (convolution (J i) (J j)).result (J k)).result x s = _
  rw [read_tabulate,ternary_cut _ _ _ (hJ i) (hJ j) (hJ k) x hs,Finset.mul_sum]
  simp only [Finset.mul_sum,coord,current]

private theorem nested_comm {α : Type*} [Fintype α] (s : SetOfLegs m)
    (F : (i : α) → (P : OrderedBinaryPartition s) → OrderedBinaryPartition P.val.1 → ℝ) :
    (∑ i,∑ P,∑ Q,F i P Q) = ∑ P,∑ Q,∑ i,F i P Q := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem quartic_array (p : Fin m → R4) (J : Component → Table ℝ q m)
    (hJ : ∀ i,NonemptyTable (J i)) (x : Word q m) {s : SetOfLegs m}
    (hs : s ⊆ support x) (o : Component) :
    projected (VertexArrayProgram.quartic (weights q p) J o).result x s =
      ∑ P : OrderedBinaryPartition s, ∑ Q : OrderedBinaryPartition P.val.1,
        coord (joinThree (current J x Q.val.1) (current J x Q.val.2) (current J x P.val.2)) o := by
  unfold VertexArrayProgram.quartic
  simp only [projected_sigma, quartic_term p J hJ x hs o]
  simp_rw [nested_comm s]
  apply Finset.sum_congr rfl
  intro P _
  apply Finset.sum_congr rfl
  intro Q _
  exact (SeparableTreeVertices.quartic ..).symm

end Color.VertexArraySemantics
