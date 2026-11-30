import GluonHardness.InclusiveArrayAmplitude
import GluonHardness.PhysicalTreeMagnitude

/-! Uniform bounds on the scalar inputs to every physical rank stage. The
induction invariant identifies selected words with actual propagated currents. -/
noncomputable section
namespace Color.PhysicalRankMagnitudes
open FourGluonSeed TreePartitions TreeCurrentRecursion TreeVertexBounds
open PhysicalTreeMagnitude RationalPolarizationFrame PhysicalRankArray SeparableTreeVertices
open ColoredTransformTable ColoredArrayConvolution RankArrayProgram

theorem propagated {n L : ℕ} (p : Fin n → Mom) (hp : ∀ i,RationalMomentumHeight.Height L (p i))
    (ε : Fin n → R4) (he : ∀ i,VectorBound (ε i) 1) (c : Fin n → ColorIndex) (S : Finset (Fin n)) :
    CurrentBound (summedCurrent (fun i => liftQ (p i)) ε c S) (2^currentBits n L) := by
  intro a μ
  unfold summedCurrent
  rw [Finset.sum_apply,Finset.sum_apply]
  calc
    _ ≤ ∑ t : Diagram S, |t.val.current (fun i => liftQ (p i)) ε c a μ| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : Diagram S, (2:ℝ)^(vertexBits n L*n) :=
      Finset.sum_le_sum (fun t _ => (diagram_bound p hp ε he c S t.val t.property).1 a μ)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,currentBits,pow_add]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast TreeDiagramCount.diagram_count_dyadic S

theorem rank_reset {q n L : ℕ} (p : Fin n → Mom) (hp : ∀ i,RationalMomentumHeight.Height L (p i))
    (d : Legs q n) (hd : d.p = fun i => liftQ (p i))
    (he : ∀ i j,VectorBound (d.wave i j) 1) (t : ℕ) (x : Word q n) (o : Component) :
    |read n (get (iterate (data d) t).result o) x| ≤ (2:ℝ)^currentBits n L := by
  rw [iteration_valid d t x o]
  split
  · unfold coord physical
    rw [hd]
    exact propagated p hp _ (fun i => he i _) _ _ _ _
  · simp

private theorem subset_cast {n : ℕ} (p : Fin n → Mom) (S : Finset (Fin n)) :
    subsetMomentum (fun i => liftQ (p i)) S = liftQ (∑ i ∈ S,p i) := by
  funext μ
  simp [subsetMomentum,liftQ,Finset.sum_apply]

theorem input_bounds {n L : ℕ} (p : Fin n → Mom) (hp : ∀ i,RationalMomentumHeight.Height L (p i))
    (S : Finset (Fin n)) :
    let P := subsetMomentum (fun i => liftQ (p i)) S
    VectorBound P ((2:ℝ)^(n+L)) ∧ |(dot P P)⁻¹|≤(2:ℝ)^(8*n*L) := by
  obtain ⟨_,_,_,h⟩ := RationalMomentumHeight.subset_bounds p hp
  dsimp only
  rw [subset_cast,dot_cast]
  constructor
  · intro μ
    calc
      _ ≤ (n:ℝ)*2^L := by exact_mod_cast (h S).1 μ
      _ ≤ _ := by rw [pow_add]; gcongr; exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  · let v := ∑ i ∈ S,p i
    let t := RationalMomentumHeight.dot v v
    change |((t : ℚ) : ℝ)⁻¹| ≤ _
    by_cases hz : t=0
    · rw [hz]; simp
    · have ht : |t⁻¹|≤(2:ℚ)^(8*n*L) := by
        rw [abs_inv, inv_eq_one_div,div_le_iff₀ (abs_pos.mpr hz)]
        exact (div_le_iff₀' (by positivity : (0:ℚ)<2^(8*n*L))).mp ((h S).2 hz)
      exact_mod_cast ht

private theorem atom_bound (c : Component) : CurrentBound (atom c) 1 := by
  intro a μ
  simp only [atom]
  split <;> norm_num

theorem coefficient_bounds {n L : ℕ} (p : Fin n → Mom) (hp : ∀ i,RationalMomentumHeight.Height L (p i))
    (S : Finset (Fin n)) (o i j k : Component) :
    let P := subsetMomentum (fun a => liftQ (p a)) S
    |leftWeight o i j P| ≤ 2^(11+n+L) ∧ |rightWeight o i j P| ≤ 2^(11+n+L) ∧
      |contact o i j k| ≤ (2:ℝ)^17 := by
  intro P
  let M : ℝ := 2^(n+L)
  have hz : VectorBound (0 : R4) M := fun _ => by simp [M]
  have hM : 0≤M := by dsimp [M]; positivity
  have hP : VectorBound P M := (input_bounds p hp S).1
  have l := joinTwo_bound hM (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤1)
    hP hz (atom_bound i) (atom_bound j) o.1 o.2
  have r := joinTwo_bound hM (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤1)
    hz hP (atom_bound i) (atom_bound j) o.1 o.2
  have c := joinThree_bound (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤1)
    (by norm_num : (0:ℝ)≤1) (atom_bound i) (atom_bound j) (atom_bound k) o.1 o.2
  have eqv : (2:ℝ)^(11+n+L)=2048*M := by simp [M,pow_add]; ring
  rw [eqv]
  exact ⟨by simpa [leftWeight,coord] using l,by simpa [rightWeight,coord] using r,
    c.trans (by norm_num)⟩

end Color.PhysicalRankMagnitudes
