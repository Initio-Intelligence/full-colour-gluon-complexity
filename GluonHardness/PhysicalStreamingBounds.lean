import GluonHardness.StreamingCoupledAccuracy
import GluonHardness.PhysicalFactorLinearHeight

namespace Color.PhysicalStreamingBounds
open FourGluonSeed TreeVertexBounds StreamingScalarEvaluator RationalPolarizationFrame
open PhysicalTreeMagnitude ScalarMonomialMagnitude InclusiveScalarMonomials FixedCouplingTreeMagnitude

theorem guard_le (n : ℕ) : guard n ≤ 36*(n+1)*((n+1).log2+1) := by
  have h₁ := Nat.lt_log2_self (n:=n+1)
  have hs : (n+3).size ≤ (n+1).log2+3 := by
    apply Nat.size_le.mpr
    rw [show (n+1).log2+3=(n+1).log2+1+2 by omega,pow_add]
    norm_num; omega
  unfold StreamingScalarEvaluator.guard
  have hh := Nat.mul_le_mul_left (4*n) hs
  nlinarith [Nat.zero_le (n*(n+1).log2)]

theorem iteration_count {n} (r : Fin n) : StreamingAccumulator.steps r≤2^(36*(n+1)*((n+1).log2+1)) :=
  (StreamingAccumulator.steps_le r).trans (Nat.pow_le_pow_right (by decide) (guard_le n))

theorem term_count {n} (r : Fin n) : Fintype.card (Index r)≤2^(36*(n+1)*((n+1).log2+1)) :=
  (guard_count r).trans (Nat.pow_le_pow_right (by decide) (guard_le n))

noncomputable def coupledTerm {n} (g : ℂ) (v : Fin n → R4) (E : Fin n → Fin 2 → R4)
    (r : Fin n) (j : Index r) := Complex.normSq g^(n-2)*contribution v E r j

theorem physical_expansion {n} (g : ℂ) (v : Fin n → R4) (E : Fin n → Fin 2 → R4) (r : Fin n) :
    helicityNorm g v E r=∑ j,coupledTerm g v E r j := by
  rw [factor,inclusive,Finset.mul_sum]; rfl

theorem coupled_height (g : ℂ) : ∃ C : ℕ, ∀ {n L} (p : Fin n → Mom)
    (_ : ∀ i,RationalMomentumHeight.Height L (p i)) (E : Fin n → Fin 2 → R4)
    (_ : ∀ i h,VectorBound (E i h) 1) (r : Fin n) (j : Index r),
    |coupledTerm g (fun i => liftQ (p i)) E r j|≤(2:ℝ)^(C*(n+1)^2*(L+1)) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (Complex.normSq g) (by norm_num : (1:ℝ)<2)
  refine ⟨k+48,?_⟩
  intro n L p hp E he r j
  rw [coupledTerm,abs_mul,abs_of_nonneg (pow_nonneg (Complex.normSq_nonneg _) _)]
  have h := mul_le_mul (pow_le_pow_left₀ (Complex.normSq_nonneg _) hk.le (n-2))
    (contribution_bound p hp E he r j) (abs_nonneg _) (by positivity)
  apply h.trans; rw [←pow_mul,←pow_add]; apply pow_le_pow_right₀ (by norm_num)
  have hl := Nat.mul_le_mul_left k (Nat.sub_le n 2)
  unfold vertexBits
  ring_nf at *; omega

theorem word_budget {n L} (p : Fin n → Mom) (hp : ∀ i,RationalMomentumHeight.Height L (p i))
    (hn : ∀ i,RationalMomentumHeight.dot (p i) (p i)=0) (hne : ∀ i,p i≠0)
    (r : Fin n) (b start count : ℕ) (hc : count≤StreamingAccumulator.steps r) :
    let z := scan (fun i => StreamingAccumulator.cell (BinaryScatteringPreparation.encoded p) r b (start+i)) count 0
    (Turing.MultiTapeTM.encIntBin z).length ≤ b+48*(n+1)^2*(L+1)+36*(n+1)*((n+1).log2+1) := by
  apply (StreamingAccumulator.accumulator_bits p hp hn hne r b start count hc).trans
  have h := guard_le n
  unfold vertexBits
  ring_nf at *; omega

end Color.PhysicalStreamingBounds
