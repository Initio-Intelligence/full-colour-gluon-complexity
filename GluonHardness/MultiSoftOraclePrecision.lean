import GluonHardness.RealSliceSamplePrecision

/-! Relative full-norm oracle errors give absolute metric-current sample errors. -/
noncomputable section
set_option maxRecDepth 10000
namespace Color.MultiSoftOraclePrecision
open FourGluonSeed TreeAmplitudeModel TreePartitions MultiSoftRecoil MultiSoftPolynomial
open MultiSoftQuantitativeTree MultiSoftPolarizationControl TreeQuantitativeExpression
open NormalizedTreeBounds QuantitativeAmplitudeBound MultiSoftAmplitudeError
open MultiSoftAmplitudePrecision MultiSoftDyadicBounds NormalizedAmplitudeModel

def normGuard (m g b : ℕ) : ℕ := 4*(4+m)+2*amplitudeGuard m g b

theorem normGuard_eq (m g b : ℕ) :
    normGuard m g b = 388*m^2+144*m*g+6*m*b+3690*m+528*g+22*b+8286 := by
  unfold normGuard amplitudeGuard controlGuard diagramGuard uniformWeight
  ring

theorem actual_amplitude_bound {m : ℕ} (q : Fin m → R4) (hq : MultiSoftChannelUnits.DirectionSeparation q)
    (E : Fin m → Fin 2 → R4) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ i μ, |q i μ| ≤ A) (hE : ∀ i a μ, |E i a μ| ≤ B)
    (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ))
    (t : ℝ) (ht0 : t ≠ 0) (ht : |t| ≤ 1)
    (hR : MultiSoftFactorControl.recoilScale m A*|t| ≤ 2)
    (hU : MultiSoftUnitBounds.variationScale m A*|t| ≤ 1/512)
    (h : Fin (4+m) → Fin 2) (c : Fin (4+m) → ColorIndex) :
    |normalizedRealAmplitude (fullMomenta q (diagonalEnergy t))
      (fun i => fullPolarizations q E (diagonalEnergy t) i (h i)) c 0 (t^(normalizationPower m))| ≤
      amplitudeBound m A B := by
  have hK := (totalControl_bounds m A (polarizationScale m A B)).1
  have hpol (i : Fin (4+m)) (a : Fin 2) := full_polarization_control q E A B hA hB hbound hE t ht hR i a
  have hN (T : TreeAmplitudeModel.Tree (4+m)) (hT : T ∈ diagrams (Finset.univ.erase (0 : Fin (4+m)))) :=
    root_cost_bound q hq (⟨T,hT⟩ : Diagram _)
  have hV (T : TreeAmplitudeModel.Tree (4+m)) (hT : T ∈ diagrams (Finset.univ.erase (0 : Fin (4+m)))) :=
    root_amputated_valid_small q hq A hA hbound hqi t ht0 ht hR hU (⟨T,hT⟩ : Diagram _)
  have hC (h : Fin (4+m) → Fin 2) (c : Fin (4+m) → ColorIndex)
      (T : TreeAmplitudeModel.Tree (4+m)) (hT : T ∈ diagrams (Finset.univ.erase (0 : Fin (4+m)))) :=
    normalized_controlled_total q hq A (polarizationScale m A B) hA hbound hqi
      (fun x i => fullPolarizations q E (diagonalEnergy x) i (h i)) c t ht hR hU
      (fun i => hpol i (h i)) (⟨T,hT⟩ : Diagram _)
  have hW (h : Fin (4+m) → Fin 2) (c : Fin (4+m) → ColorIndex)
      (T : TreeAmplitudeModel.Tree (4+m)) (hT : T ∈ diagrams (Finset.univ.erase (0 : Fin (4+m)))) :
      (normalizedExpression (factors q hq) (fun x i => fullPolarizations q E (diagonalEnergy x) i (h i))
        c (normalizationPower m) T).weight ≤ uniformWeight m := by
    have hh := (mem_diagrams _ _).mp hT
    have hl : T.leaves.length=3+m := by
      rw [← List.toFinset_card_of_nodup hh.2.1,hh.2.2]
      simp
    simpa only [hl,uniformWeight] using normalized_weight (factors q hq)
      (fun x i => fullPolarizations q E (diagonalEnergy x) i (h i)) c (normalizationPower m) T
  have hh := (QuantitativeAmplitudeBound.real_error (factors q hq) (diagonalMomenta q)
    (fun x i => fullPolarizations q E (diagonalEnergy x) i (h i)) c (normalizationPower m) 0 t
    (control m A B) (uniformWeight m) ht0 hK hN hV (hC h c) (hW h c)
    (MultiSoftMomentumControl.vector_mono (hpol 0 (h 0))
      (totalControl_bounds m A (polarizationScale m A B)).2.1 (abs_nonneg t))).1
  simpa only [diagonalMomenta,MultiSoftJointMomentum.actualMomenta,← diagonalEnergy_ratio,amplitudeBound,MultiSoftAmplitudeError.control] using hh

theorem normalized_norm_bound {m : ℕ} (q : Fin m → R4) (hq : MultiSoftChannelUnits.DirectionSeparation q)
    (E : Fin m → Fin 2 → R4) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ i μ, |q i μ| ≤ A) (hE : ∀ i a μ, |E i a μ| ≤ B)
    (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ))
    (t : ℝ) (ht0 : t ≠ 0) (ht : |t| ≤ 1)
    (hR : MultiSoftFactorControl.recoilScale m A*|t| ≤ 2)
    (hU : MultiSoftUnitBounds.variationScale m A*|t| ≤ 1/512) :
    t^(m*(m+1))*TreeInclusiveObservable.squaredNorm
      (fullMomenta q (diagonalEnergy t)) (fullPolarizations q E (diagonalEnergy t)) 0 ≤
      (16 : ℝ)^(4+m)*(amplitudeBound m A B)^2 := by
  rw [← MultiSoftErrorLimit.normalization_square,normalized_squaredNorm]
  have hb := actual_amplitude_bound q hq E A B hA hB hbound hE hqi t ht0 ht hR hU
  have hA0 := amplitude_nonneg m A B
  calc
    _ ≤ ∑ _h : Fin (4+m) → Fin 2, ∑ _c : Fin (4+m) → ColorIndex, (amplitudeBound m A B)^2 := by
      apply Finset.sum_le_sum; intro h _
      apply Finset.sum_le_sum; intro c _
      have hh := hb h c
      have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
      simpa only [sq_abs] using hs
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,ColorIndex,
        nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      rw [← mul_assoc,← mul_pow]
      norm_num

theorem normalized_norm_dyadic {m : ℕ} (q : Fin m → R4) (hq : MultiSoftChannelUnits.DirectionSeparation q)
    (E : Fin m → Fin 2 → R4) (g b L k : ℕ)
    (hbound : ∀ i μ, |q i μ| ≤ (2 : ℝ)^g) (hE : ∀ i a μ, |E i a μ| ≤ (2 : ℝ)^b)
    (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ))
    (hk : L+precisionGuard m g b ≤ k) :
    ((1/2 : ℝ)^k)^(m*(m+1))*TreeInclusiveObservable.squaredNorm
      (fullMomenta q (diagonalEnergy ((1/2 : ℝ)^k)))
      (fullPolarizations q E (diagonalEnergy ((1/2 : ℝ)^k))) 0 ≤ (2 : ℝ)^normGuard m g b := by
  have hr := radius_bounds m g b L k hk
  have ht : |(1/2 : ℝ)^k| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  apply (normalized_norm_bound q hq E (2^g) (2^b) (by positivity) (by positivity)
    hbound hE hqi ((1/2 : ℝ)^k) (by positivity) ht hr.1 hr.2).trans
  have hs : (amplitudeBound m (2^g) (2^b))^2 ≤ (2 : ℝ)^(amplitudeGuard m g b*2) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (amplitude_nonneg _ _ _) (amplitude_dyadic m g b) 2
  have h16 : (16 : ℝ)^(4+m) ≤ (2 : ℝ)^(4*(4+m)) := by rw [pow_mul]; norm_num
  have hh := dyadic_mul (4*(4+m)) (amplitudeGuard m g b*2) h16 hs (sq_nonneg _)
  exact hh.trans (pow_le_pow_right₀ (by norm_num) (by unfold normGuard; omega))

/-- Relative error is preserved by the physical normalization, then bounded
    absolutely using the normalized observable rather than the pole-sized raw norm. -/
theorem relative_rescale (s x y ε B : ℝ) (hs : 0 ≤ s) (hε : 0 ≤ ε)
    (hrel : |y-x| ≤ ε*x) (hB : s*x ≤ B) :
    |s*y/mass-s*x/mass| ≤ ε*B := by
  have hid : s*y/mass-s*x/mass=(s*(y-x))*mass⁻¹ := by ring
  rw [hid,abs_mul,abs_mul,abs_of_nonneg hs,abs_of_pos (inv_pos.mpr mass_pos)]
  calc
    _ ≤ s*|y-x| := mul_le_of_le_one_right (mul_nonneg hs (abs_nonneg _)) SeedMassBound.mass_inverse_le_one
    _ ≤ s*(ε*x) := mul_le_mul_of_nonneg_left hrel hs
    _ = ε*(s*x) := by ring
    _ ≤ ε*B := mul_le_mul_of_nonneg_left hB hε

/-- L bits of absolute accuracy after accounting for both finite-energy bias
    and the relative error in the single raw full-norm oracle answer. -/
theorem relative_sample_error {m : ℕ} (q : Fin m → R4)
    (hq : MultiSoftChannelUnits.DirectionSeparation q) (E : Fin m → Fin 2 → R4)
    (g b L k p : ℕ) (hbound : ∀ i μ, |q i μ| ≤ (2 : ℝ)^g)
    (hE : ∀ i a μ, |E i a μ| ≤ (2 : ℝ)^b)
    (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ))
    (hk : L+1+precisionGuard m g b ≤ k) (hp : L+1+normGuard m g b ≤ p)
    (z : ℂ) (y : ℝ)
    (hbias : ‖(RealSliceMetricPrecision.sample q E ((1/2 : ℝ)^k) : ℂ)-z‖ ≤ (1/2 : ℝ)^(L+1))
    (hrel : |y-TreeInclusiveObservable.squaredNorm
      (fullMomenta q (diagonalEnergy ((1/2 : ℝ)^k)))
      (fullPolarizations q E (diagonalEnergy ((1/2 : ℝ)^k))) 0| ≤
      (1/2 : ℝ)^p*TreeInclusiveObservable.squaredNorm
      (fullMomenta q (diagonalEnergy ((1/2 : ℝ)^k)))
      (fullPolarizations q E (diagonalEnergy ((1/2 : ℝ)^k))) 0) :
    ‖((((1/2 : ℝ)^k)^(m*(m+1))*y/mass : ℝ) : ℂ)-z‖ ≤ (1/2 : ℝ)^L := by
  have hnorm := normalized_norm_dyadic q hq E g b (L+1) k hbound hE hqi hk
  have hr := relative_rescale (((1/2 : ℝ)^k)^(m*(m+1))) _ y ((1/2 : ℝ)^p)
    ((2 : ℝ)^normGuard m g b) (by positivity) (by positivity) hrel hnorm
  have htail := dyadic_product_tail ((2 : ℝ)^normGuard m g b) (normGuard m g b) (L+1) p
    le_rfl (by omega)
  have herr : |(((1/2 : ℝ)^k)^(m*(m+1))*y/mass)-
      RealSliceMetricPrecision.sample q E ((1/2 : ℝ)^k)| ≤ (1/2 : ℝ)^(L+1) := by
    exact hr.trans (by simpa only [mul_comm] using htail)
  have hc : ‖(((((1/2 : ℝ)^k)^(m*(m+1))*y/mass : ℝ) : ℂ))-
      (RealSliceMetricPrecision.sample q E ((1/2 : ℝ)^k) : ℂ)‖ ≤ (1/2 : ℝ)^(L+1) := by
    simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using herr
  calc
    _ ≤ ‖(((((1/2 : ℝ)^k)^(m*(m+1))*y/mass : ℝ) : ℂ))-
          (RealSliceMetricPrecision.sample q E ((1/2 : ℝ)^k) : ℂ)‖+
        ‖(RealSliceMetricPrecision.sample q E ((1/2 : ℝ)^k) : ℂ)-z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (1/2 : ℝ)^(L+1)+(1/2 : ℝ)^(L+1) := add_le_add hc hbias
    _ = _ := by rw [pow_succ]; ring

open SeedAngularCurrent RealSliceCurrent RealSliceDirectionControl
open RealSliceChannelUnits RealSlicePhysicalBasis

theorem actual_grid_oracle_error (parentZ parentW : ∀ j : ℕ, Fin 4 ⊕ Fin j)
    (m j J s B L k p : ℕ) (hj : j ≤ J) (hs : s ≤ B)
    (hl : PolynomialCurrentPath.Legal (Zpath hardZ hardW parentZ parentW j)
      (Wpath hardZ hardW parentZ parentW j) m s)
    (hk : L+1+precisionGuard m (directionGuard m J B) 0 ≤ k)
    (hp : L+1+normGuard m (directionGuard m J B) 0 ≤ p) (y : ℝ)
    (hrel : |y-TreeInclusiveObservable.squaredNorm
      (fullMomenta (softDirections parentZ parentW j s m) (diagonalEnergy ((1/2 : ℝ)^k)))
      (fullPolarizations (softDirections parentZ parentW j s m) (softBasis parentZ parentW j s m)
        (diagonalEnergy ((1/2 : ℝ)^k))) 0| ≤
      (1/2 : ℝ)^p*TreeInclusiveObservable.squaredNorm
      (fullMomenta (softDirections parentZ parentW j s m) (diagonalEnergy ((1/2 : ℝ)^k)))
      (fullPolarizations (softDirections parentZ parentW j s m) (softBasis parentZ parentW j s m)
        (diagonalEnergy ((1/2 : ℝ)^k))) 0) :
    ‖((((1/2 : ℝ)^k)^(m*(m+1))*y/mass : ℝ) : ℂ)-
      Matrix.trace (PolynomialCurrentPath.metric (Zpath hardZ hardW parentZ parentW j)
        (Wpath hardZ hardW parentZ parentW j) seed (s : ℂ) m)‖ ≤ (1/2 : ℝ)^L := by
  apply relative_sample_error (softDirections parentZ parentW j s m)
    (separation parentZ parentW j s m (by simpa using hl)) (softBasis parentZ parentW j s m)
    (directionGuard m J B) 0 L k p
  · simpa using actual_direction_bound parentZ parentW m j J s B hj hs
  · intro i a μ
    simpa using RealSlicePhysicalBasisBound.softBasis_coordinate parentZ parentW j s m i a μ
  · simpa using actual_quarter_integral parentZ parentW m j J s B hj hs
  · exact hk
  · exact hp
  · exact RealSliceSamplePrecision.sample_error parentZ parentW m j J s B (L+1) k hj hs hl hk
  · exact hrel

#print axioms relative_rescale
#print axioms relative_sample_error
#print axioms actual_grid_oracle_error
#print axioms actual_amplitude_bound
#print axioms normalized_norm_bound
#print axioms normalized_norm_dyadic
end Color.MultiSoftOraclePrecision
