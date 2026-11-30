import GluonHardness.FourGluonSeed

/-! An explicit lower bound from the checked nonzero physical seed amplitude. -/
noncomputable section
namespace Color.SeedMassBound
open FourGluonSeed

theorem mass_eq_sum : mass=∑ c, ∑ h : Polarizations,
    Complex.normSq (feynmanAmplitude (fun i => polarization i (h i)) c) := by
  simp only [mass,Matrix.trace,Matrix.diag,rawDensity_entry,Complex.re_sum,Complex.star_def,Complex.mul_conj,
    Complex.ofReal_re]

theorem mass_lower : (9 : ℝ) ≤ mass := by
  rw [mass_eq_sum]
  have hc : (∑ h : Polarizations, Complex.normSq (feynmanAmplitude (fun i => polarization i (h i)) witnessColors)) ≤
      ∑ c, ∑ h : Polarizations, Complex.normSq (feynmanAmplitude (fun i => polarization i (h i)) c) := by
    apply Finset.single_le_sum (a := witnessColors)
      (f := fun c => ∑ h : Polarizations, Complex.normSq (feynmanAmplitude (fun i => polarization i (h i)) c))
    · intro c _
      exact Finset.sum_nonneg (fun h _ => Complex.normSq_nonneg _)
    · exact Finset.mem_univ _
  have hh : Complex.normSq (feynmanAmplitude (fun i => polarization i (allZ i)) witnessColors) ≤
      ∑ h : Polarizations, Complex.normSq (feynmanAmplitude (fun i => polarization i (h i)) witnessColors) :=
    Finset.single_le_sum (f := fun h : Polarizations =>
      Complex.normSq (feynmanAmplitude (fun i => polarization i (h i)) witnessColors))
      (fun h _ => Complex.normSq_nonneg _) (Finset.mem_univ allZ)
  have hw : Complex.normSq (feynmanAmplitude (fun i => polarization i (allZ i)) witnessColors)=9 := by
    rw [witness_amplitude]
    norm_num [Complex.normSq_apply]
  exact hw ▸ hh.trans hc

theorem mass_inverse_le_one : mass⁻¹ ≤ 1 := by
  have hm : 1 ≤ mass := by linarith [mass_lower]
  exact inv_le_one_of_one_le₀ hm

#print axioms mass_lower
#print axioms mass_inverse_le_one
end Color.SeedMassBound
