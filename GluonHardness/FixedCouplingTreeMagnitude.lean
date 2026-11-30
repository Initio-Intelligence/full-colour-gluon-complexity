import GluonHardness.TreeCouplingAmplitude
import GluonHardness.PhysicalTreeMagnitude

/-! Global upper bound for the literal coupled tree and any physical basis,
including a fixed complex algebraic coupling. -/
noncomputable section
namespace Color.FixedCouplingTreeMagnitude
open FourGluonSeed TreeAmplitudeModel TreeInclusiveObservable TreeInclusiveBasis
open RationalPolarizationFrame PhysicalTreeMagnitude
open scoped BigOperators

def helicityNorm {n : ℕ} (g : ℂ) (p : Fin n → R4) (e : Fin n → Fin 2 → R4) (root : Fin n) :=
  ∑ h : Fin n → Fin 2, ∑ c : Fin n → ColorIndex,
    Complex.normSq (TreeCouplingAmplitude.amplitude g p
      (fun i => PhysicalPolarizationCompleteness.helicityVector (e i) (h i)) c root)

theorem factor {n : ℕ} (g : ℂ) (p : Fin n → R4) (e : Fin n → Fin 2 → R4) (root : Fin n) :
    helicityNorm g p e root = (Complex.normSq g)^(n-2)*squaredNorm p e root := by
  unfold helicityNorm
  simp_rw [TreeCouplingAmplitude.amplitude_scaling,Complex.normSq_mul,map_pow,←Finset.mul_sum]
  rw [TreeComplexAmplitude.complex_helicity_squaredNorm]

theorem global_upper (g : ℂ) : ∃ C : ℕ, ∀ {n L : ℕ} (p : Fin n → Mom)
    (_hp : ∀ j, RationalMomentumHeight.Height L (p j))
    (hn : ∀ i, RationalMomentumHeight.dot (p i) (p i)=0) (hne : ∀ i,p i≠0)
    (e : Fin n → Fin 2 → R4) (root : Fin n),
    let v := fun i => liftQ (p i)
    (∑ i, v i)=0 →
    (∀ k,TreeWardTheorem.InternalChannelsRegular v (Finset.univ.erase k)) →
    PhysicalBasis v e → helicityNorm g v e root ≤ 2^(C*(n+1)^2*(L+1)) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (Complex.normSq g) (by norm_num : (1:ℝ)<2)
  refine ⟨64+k,?_⟩
  intro n L p hp hn hne e root v hcons hreg he
  have hv (j) : v j≠0 := by
    intro h
    apply hne j
    funext μ; change p j μ=0
    have hh := congrFun h μ
    change ((p j μ : ℚ) : ℝ) = 0 at hh
    exact_mod_cast hh
  have hnull (j) : dot (v j) (v j)=0 := by rw [dot_cast,hn]; norm_num
  rw [factor,squaredNorm_basis_independent v e (fun j a => liftQ (frame (p j) a)) root
    hcons hnull hv hreg he (physicalBasis p hn hne)]
  calc
    _ ≤ ((2:ℝ)^k)^(n-2) * 2^(inclusiveBits n L) :=
      mul_le_mul (pow_le_pow_left₀ (Complex.normSq_nonneg _) hk.le _) (inclusive_bound p hp hn hne root)
        (squaredNorm_nonneg _ _ _) (by positivity)
    _ ≤ _ := by
      rw [←pow_mul,←pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      have hb := inclusiveBits_le n L
      have hh : k*(n-2) ≤ k*n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      nlinarith [Nat.zero_le (k*n^2),Nat.zero_le (k*(n+1)^2*L),Nat.zero_le (k*n)]

#print axioms global_upper
end Color.FixedCouplingTreeMagnitude
