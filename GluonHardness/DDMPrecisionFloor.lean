import GluonHardness.DDMColorContraction
import GluonHardness.ProjectedPrecisionFloor

noncomputable section
namespace Color.DDMPrecisionFloor
open RationalMomentumHeight RationalPolarizationFrame RealNullSpinors
open DDMColorContraction ProjectedPrecisionFloor

/-- The constant depends only on the fixed coupling. The signed spinors exist
for every null input, and the estimate applies to any such representation. -/
theorem all_colors (g : ℂ) (hg : g≠0) :
    ∃ C : ℕ, ∀ {n : ℕ} (L : ℕ) (p : Fin n → RationalMomentumHeight.Q4)
      (_ht : ∀ i,Height L (p i)) (_regular : ∀ i j,i≠j → invariant (p i) (p j)≠0)
      (s : Fin n → Spinor) (sgn : Fin n → ℝ) (_hs : ∀ i,sgn i=1 ∨ sgn i= -1)
      (_hp : ∀ i,liftQ (p i)=sgn i • momentumOf (s i))
      (a b : Fin n) (l : List (Fin n)) (_ab : a≠b) (_al : a∉l) (_bl : b∉l) (_hl : l.Nodup),
      ((2:ℝ)^(C*(l.length+2)*(L+1)))⁻¹ ≤ ∑ c,Complex.normSq (ddm g s a b l c) := by
  obtain ⟨C,hC⟩ := projected_floor g hg
  refine ⟨C,?_⟩
  intro n L p ht hr s sgn hs hp a b l hab hal hbl hl
  exact (hC L p ht hr s sgn hs hp a b l hab hal hbl hl).trans (projected_le_colors hab g s l hal hbl)

end Color.DDMPrecisionFloor
