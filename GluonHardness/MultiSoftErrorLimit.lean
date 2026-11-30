import GluonHardness.MultiSoftAmplitudeError
import GluonHardness.MultiSoftInclusiveLimit
import GluonHardness.LimitErrorIdentification

/-! Identification of the explicit quantitative reference with the full ordered sum. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace Color.MultiSoftErrorLimit
open FourGluonSeed MultiSoftRecoil MultiSoftPolynomial MultiSoftAmplitudeError
open Filter Topology

theorem normalization_square (m : ℕ) (t : ℝ) : (t^(normalizationPower m))^2=t^(m*(m+1)) := by
  have he : normalizationPower m*2=((m*(m+1) : ℕ) : ℤ) := by
    unfold normalizationPower
    rw [Int.ediv_mul_cancel (Int.two_dvd_mul_add_one (m : ℤ))]
    push_cast
    rfl
  rw [show (t^(normalizationPower m))^2=t^(normalizationPower m*(2 : ℤ)) by
    rw [zpow_mul]; rfl,he,zpow_natCast]

def errorScale (m : ℕ) (A B : ℝ) : ℝ :=
  (16 : ℝ)^(4+m)*(2*amplitudeBound m A B*((uniformWeight m : ℝ)+1)*amplitudeBound m A B)

theorem eventually_small (m : ℕ) (A : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, |t| ≤ 1 ∧ MultiSoftFactorControl.recoilScale m A*|t| ≤ 2 ∧
      MultiSoftUnitBounds.variationScale m A*|t| ≤ 1/512 := by
  have habs : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto
  have hr : Tendsto (fun t : ℝ => MultiSoftFactorControl.recoilScale m A*|t|) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul habs
  have hu : Tendsto (fun t : ℝ => MultiSoftUnitBounds.variationScale m A*|t|) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul habs
  filter_upwards [habs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1)),
    hr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<2)),
    hu.eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1/512))] with t ht hr hu
  exact ⟨ht.le,hr.le,hu.le⟩

theorem reference_eq_ordered {m : ℕ} (q : Fin m → R4)
    (hq : MultiSoftChannelUnits.DirectionSeparation q) (E : Fin m → Fin 2 → R4)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ i μ, |q i μ| ≤ A) (hE : ∀ i a μ, |E i a μ| ≤ B)
    (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ))
    (htrans : ∀ i a, dot (q i) (E i a)=0) :
    referenceValue q hq E=MultiSoftInclusiveLimit.orderedSquaredNorm q E := by
  have hlim := MultiSoftInclusiveLimit.inclusive_diagonal_power_limit q E hq htrans
  have hfun : (fun t : ℝ => t^(m*(m+1))*TreeInclusiveObservable.squaredNorm
      (fullMomenta q (diagonalEnergy t)) (fullPolarizations q E (diagonalEnergy t)) 0)=
      (fun t : ℝ => t^(m*(m+1))*TreeInclusiveObservable.squaredNorm
      (fullMomenta q (ratioEnergy (JointSoftRegularization.diagonal m t)))
      (fullPolarizations q E (ratioEnergy (JointSoftRegularization.diagonal m t))) 0) := by
    funext t
    rw [diagonalEnergy_ratio]
    rfl
  have hb : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      |t^(m*(m+1))*TreeInclusiveObservable.squaredNorm
        (fullMomenta q (diagonalEnergy t)) (fullPolarizations q E (diagonalEnergy t)) 0-
        referenceValue q hq E| ≤ errorScale m A B*|t| := by
    filter_upwards [(eventually_small m A).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t hs ht
    have hh := full_error q hq E A B hA hB hbound hE hqi t ht hs.1 hs.2.1 hs.2.2
    rw [normalization_square] at hh
    convert hh using 1
    unfold errorScale
    ring
  have he := LimitErrorIdentification.value_eq (l := 𝓝[≠] (0 : ℝ))
    (fun t : ℝ => t^(m*(m+1))*TreeInclusiveObservable.squaredNorm
      (fullMomenta q (diagonalEnergy t)) (fullPolarizations q E (diagonalEnergy t)) 0)
    (fun t : ℝ => t) (MultiSoftInclusiveLimit.orderedSquaredNorm q E)
    (referenceValue q hq E) (errorScale m A B)
    (by rw [hfun]; exact hlim)
    (tendsto_id.mono_left nhdsWithin_le_nhds) hb
  exact he.symm

#print axioms reference_eq_ordered
end Color.MultiSoftErrorLimit
