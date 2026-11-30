import GluonHardness.FixedAlgebraicCouplingNormalization
import GluonHardness.FixedCouplingTreeMagnitude
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Complex.Module

noncomputable section
namespace Color.ConjugationClosedCoupling
open SourceCountingReduction Turing.MultiTapeTM RationalInterpolationRuntime
open scoped ComplexConjugate

def generators (g : ℂ) : Finset ℂ := {g,conj g,Complex.I,((Real.sqrt 2:ℝ):ℂ),((Real.sqrt 3:ℝ):ℂ)}
def field (g : ℂ) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (generators g : Set ℂ)

theorem norm_algebraic {g : ℂ} (h : IsAlgebraic ℚ g) : IsAlgebraic ℚ (Complex.normSq g) := by
  have hc : IsAlgebraic ℚ (conj g) := h.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom
  apply (isAlgebraic_algebraMap_iff (R:=ℚ) (S:=ℝ) (A:=ℂ) Complex.ofReal_injective).mp
  change IsAlgebraic ℚ ((Complex.normSq g:ℝ):ℂ)
  rw [←Complex.mul_conj]; exact (h.isIntegral.mul hc.isIntegral).isAlgebraic

theorem integral_square (x : ℂ) (q : ℚ) (h : x^2=(q:ℂ)) : IsIntegral ℚ x := by
  refine ⟨Polynomial.X^2-Polynomial.C q,Polynomial.monic_X_pow_sub_C _ (by decide),?_⟩
  simp [h]

theorem degree_finite {g : ℂ} (hg : IsAlgebraic ℚ g) : FiniteDimensional ℚ (field g) := by
  apply IntermediateField.finiteDimensional_adjoin
  intro z hz
  change z∈generators g at hz
  simp only [generators,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact hg.isIntegral
  · exact (hg.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom).isIntegral
  · exact integral_square _ (-1) (by norm_num)
  · apply integral_square _ 2
    norm_cast; norm_num [Real.sq_sqrt]
  · apply integral_square _ 3
    norm_cast; norm_num [Real.sq_sqrt]

theorem closed (g z : ℂ) (hz : z∈field g) : conj z∈field g := by
  have gen {w : ℂ} (h : w∈generators g) : w∈field g := IntermediateField.subset_adjoin _ _ h
  apply IntermediateField.adjoin_induction (F:=ℚ) (motive:=fun w _ => conj w∈field g) _ _ _ _ _ hz
  · intro w hw
    change w∈generators g at hw
    simp only [generators,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · apply gen; simp [generators]
    · simp only [Complex.conj_conj]; apply gen; simp [generators]
    · rw [Complex.conj_I]; apply (field g).neg_mem; apply gen; simp [generators]
    · rw [Complex.conj_ofReal]; apply gen; simp [generators]
    · rw [Complex.conj_ofReal]; apply gen; simp [generators]
  · intro a; simpa using (field g).algebraMap_mem a
  · intro x y _ _ hx hy; simpa using (field g).add_mem hx hy
  · intro x _ hx; simpa using (field g).inv_mem hx
  · intro x y _ _ hx hy; simpa using (field g).mul_mem hx hy

theorem powers (g : ℂ) (hg : g≠0) (ha : IsAlgebraic ℚ g) :
    ∃ f : ℕ×ℕ → Fraction,ComputableInPolyTime f (encPair encUnary encUnary) fractionEncoding ∧
      (∀ e k,0<(f (e,k)).2) ∧ ∀ e k,
      |FixedCouplingBisection.lower (f (e,k))-(Complex.normSq g)^e|≤(1/2:ℝ)^k*(Complex.normSq g)^e :=
  FixedAlgebraicCouplingNormalization.exists_relative_powers _ (Complex.normSq_pos.mpr hg) (norm_algebraic ha)

end Color.ConjugationClosedCoupling
