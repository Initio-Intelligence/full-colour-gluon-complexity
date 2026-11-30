import GluonHardness.RealSliceGeneric
import GluonHardness.MultiSoftChannelUnits

/-! The actual Legal real-slice directions satisfy every channel separation premise. -/
noncomputable section
namespace Color.RealSliceChannelUnits
open RealDirectionGeneric RealSliceGeneric SeedAngularCurrent

def softDirections (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (u s : ℂ) (n : ℕ)
    (i : Fin n) : FourGluonSeed.R4 := realDirection (coordinates parentZ parentW u s n (softLabel n i))

theorem separation (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (u s : ℂ) (n : ℕ)
    (hl : PolynomialCurrentPath.Legal (RealSliceCurrent.Zpath hardZ hardW parentZ parentW u)
      (RealSliceCurrent.Wpath hardZ hardW parentZ parentW u) n s) :
    MultiSoftChannelUnits.DirectionSeparation (softDirections parentZ parentW u s n) := by
  have hi := coordinates_injective parentZ parentW u s n hl
  constructor
  · intro i
    exact realDirection_null _
  · intro i j hij
    apply ne_of_gt
    apply realDirection_dot_pos
    intro he
    have hh := finSumFinEquiv.injective (hi he)
    exact hij (Sum.inr.inj hh)
  · intro h i
    have hd : hardZ h ≠ coordinates parentZ parentW u s n (softLabel n i) := by
      rw [← coordinates_hard parentZ parentW u s n h]
      intro he
      have hh := finSumFinEquiv.injective (hi he)
      cases hh
    have hp := realDirection_dot_pos _ _ hd
    rw [hard_direction,TreeSoftRecoil.dot_smul_left] at hp
    intro hz
    change FourGluonSeed.dot (FourGluonSeed.momentum h)
      (realDirection (coordinates parentZ parentW u s n (softLabel n i)))=0 at hz
    rw [hz,mul_zero] at hp
    exact (lt_irrefl 0) hp

#print axioms separation
end Color.RealSliceChannelUnits
