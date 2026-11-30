import GluonHardness.RealSliceAmplitudeLimit
import GluonHardness.MultiSoftAmplitudePrecision

/-! Quantitative nonresonance and physical-basis validity at finite soft parameters. -/
noncomputable section
namespace Color.MultiSoftFiniteKinematics
open FourGluonSeed TreePartitions TreeSoftTheorem TreeWardTheorem MultiSoftRecoil MultiSoftPolynomial
open MultiSoftCoefficientBound MultiSoftUnitBounds MultiSoftFactorControl MultiSoftChannelUnits
open MultiSoftWeightedUnits Polynomial
variable {m : ℕ}

def AllChannelsNonzero (p : Fin (4+m) → R4) : Prop :=
  ∀ S : Finset (Fin (4+m)), 2≤S.card → 2≤Sᶜ.card →
    dot (subsetMomentum p S) (subsetMomentum p S)≠0

theorem recoil_positive (q : Fin m → R4) (A t : ℝ)
    (hbound : ∀ i μ, |q i μ|≤A) (ht : |t|≤1) (hr : recoilScale m A*|t|≤2) :
    1≤dot (totalOutgoing q (diagonalEnergy t)) ell := by
  have hc := (recoil_control q A hbound t ht).difference
  rw [recoilPoly_zero] at hc
  have hl := (abs_le.mp (hc.trans hr)).1
  rw [recoilPoly_eval] at hl
  linarith

theorem channel_nonzero (q : Fin m → R4) (hq : DirectionSeparation q) (A t : ℝ)
    (hA : 0≤A) (hbound : ∀ i μ, |q i μ|≤A)
    (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ))
    (ht0 : t≠0) (ht : |t|≤1) (hr : recoilScale m A*|t|≤2)
    (hc : variationScale m A*|t|≤1/512)
    (S : Finset (Fin 4 ⊕ Fin m)) (hS : 2≤S.card) (hSc : 2≤Sᶜ.card) :
    dot (∑ i∈S, MultiSoftRecoil.momenta q (diagonalEnergy t) i)
      (∑ i∈S, MultiSoftRecoil.momenta q (diagonalEnergy t) i)≠0 := by
  obtain ⟨d,U,hfactor,hU0⟩ := exists_channel_unit q hq S hS hSc
  have hU := (channel_unit_bounds q A hA hbound hqi S U d hfactor hU0 t ht hc).1
  have hUne : U.eval t≠0 := by intro he; rw [he,abs_zero] at hU; norm_num at hU
  have hn : (channelNumerator q S).eval t≠0 := by
    rw [hfactor,eval_mul,eval_pow,eval_X]
    exact mul_ne_zero (pow_ne_zero _ ht0) hUne
  have hR : dot (totalOutgoing q (diagonalEnergy t)) ell≠0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (recoil_positive q A t hbound ht hr))
  rw [channelNumerator_eval q S t hR] at hn
  exact (mul_ne_zero_iff.mp hn).2

theorem all_channels_nonzero (q : Fin m → R4) (hq : DirectionSeparation q) (A t : ℝ)
    (hA : 0≤A) (hbound : ∀ i μ, |q i μ|≤A)
    (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ))
    (ht0 : t≠0) (ht : |t|≤1) (hr : recoilScale m A*|t|≤2)
    (hc : variationScale m A*|t|≤1/512) :
    AllChannelsNonzero (fullMomenta q (diagonalEnergy t)) := by
  intro S hS hSc
  have hh := channel_nonzero q hq A t hA hbound hqi ht0 ht hr hc (sumLabels S)
    (by simpa only [sumLabels,Finset.card_map] using hS)
    (by rw [←sumLabels_compl]; simpa only [sumLabels,Finset.card_map] using hSc)
  simpa only [sumLabels,Finset.sum_map,Equiv.toEmbedding_apply,fullMomenta,
    Function.comp_apply,subsetMomentum] using hh

theorem AllChannelsNonzero.internal {p : Fin (4+m) → R4} (hp : AllChannelsNonzero p)
    (root : Fin (4+m)) : InternalChannelsRegular p (Finset.univ.erase root) := by
  intro S _ hS hSc
  apply hp S hS
  rw [Finset.card_compl,Fintype.card_fin]
  have hh : (Finset.univ.erase root).card=4+m-1 := by simp
  rw [hh] at hSc
  omega

theorem AllChannelsNonzero.momenta_nonzero {p : Fin (4+m) → R4} (hp : AllChannelsNonzero p)
    (hnull : ∀ i, dot (p i) (p i)=0) (i : Fin (4+m)) : p i≠0 := by
  letI : Nontrivial (Fin (4+m)) := ⟨⟨0,1,by norm_num; omega⟩⟩
  obtain ⟨j,hji⟩ := exists_ne i
  have hij : i≠j := Ne.symm hji
  have hpair : ({i,j} : Finset (Fin (4+m))).card=2 := Finset.card_pair hij
  have hh := hp {i,j} (by omega) (by rw [Finset.card_compl,Fintype.card_fin,hpair]; omega)
  intro he
  apply hh
  simp only [subsetMomentum,Finset.sum_pair hij,he,zero_add,hnull]

theorem dyadic_channels (q : Fin m → R4) (hq : DirectionSeparation q)
    (g b L k : ℕ) (hbound : ∀ i μ, |q i μ|≤(2 : ℝ)^g)
    (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ))
    (hk : L+MultiSoftAmplitudePrecision.precisionGuard m g b≤k) :
    AllChannelsNonzero (fullMomenta q (diagonalEnergy ((1/2 : ℝ)^k))) := by
  have hr := MultiSoftAmplitudePrecision.radius_bounds m g b L k hk
  apply all_channels_nonzero q hq (2^g) ((1/2)^k) (by positivity) hbound hqi
    (by positivity) _ hr.1 hr.2
  rw [abs_of_nonneg (by positivity : 0≤(1/2 : ℝ)^k)]
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem full_physical_basis (q : Fin m → R4) (E : Fin m → Fin 2 → R4) (e : Fin m → ℝ)
    (hE : ∀ i a, dot (q i) (E i a)=0)
    (hEE : ∀ i a b, dot (E i a) (E i b)=-(if a=b then 1 else 0))
    (hn : dot (totalOutgoing q e) ell≠0) :
    TreeInclusiveBasis.PhysicalBasis (fullMomenta q e) (fullPolarizations q E e) := by
  intro i
  constructor
  · exact full_polarizations_transverse q E e hE hn i
  · intro a b
    have hE' : ∀ i a b, dot (E i a) (E i b)=if a=b then -1 else 0 := by
      intro j a b
      rw [hEE]
      split_ifs <;> norm_num
    rw [full_polarizations_orthonormal q E e hE']
    split_ifs <;> norm_num

/-- Actual finite dyadic points satisfy the channel and physical-basis promises;
energy signs are proved separately from future directions. -/
theorem dyadic_kinematics (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (hq : DirectionSeparation q) (g b L k : ℕ)
    (hbound : ∀ i μ, |q i μ|≤(2 : ℝ)^g)
    (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ))
    (hE : ∀ i a, dot (q i) (E i a)=0)
    (hEE : ∀ i a b, dot (E i a) (E i b)=-(if a=b then 1 else 0))
    (hk : L+MultiSoftAmplitudePrecision.precisionGuard m g b≤k) :
    let p := fullMomenta q (diagonalEnergy ((1/2 : ℝ)^k))
    (∑ i,p i)=0 ∧ (∀ i,dot (p i) (p i)=0) ∧ (∀ i,p i≠0) ∧
      AllChannelsNonzero p ∧ (∀ root,InternalChannelsRegular p (Finset.univ.erase root)) ∧
      TreeInclusiveBasis.PhysicalBasis p (fullPolarizations q E (diagonalEnergy ((1/2 : ℝ)^k))) := by
  have hr := MultiSoftAmplitudePrecision.radius_bounds m g b L k hk
  have ht : |(1/2 : ℝ)^k|≤1 := by
    rw [abs_of_nonneg (by positivity : 0≤(1/2 : ℝ)^k)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hn : dot (totalOutgoing q (diagonalEnergy ((1/2 : ℝ)^k))) ell≠0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (recoil_positive q (2^g) ((1/2)^k) hbound ht hr.1))
  have hc := dyadic_channels q hq g b L k hbound hqi hk
  have hp := full_null q _ hq.null hn
  exact ⟨full_conservation q _,hp,hc.momenta_nonzero hp,hc,hc.internal,full_physical_basis q E _ hE hEE hn⟩

#print axioms all_channels_nonzero
#print axioms AllChannelsNonzero.internal
#print axioms AllChannelsNonzero.momenta_nonzero
#print axioms dyadic_channels
#print axioms dyadic_kinematics
end Color.MultiSoftFiniteKinematics
