import GluonHardness.RealSliceRationalDirections
import GluonHardness.RealSliceChannelUnits

/-! Discharge direction lattice and height inputs for the actual bounded real nodes. -/
noncomputable section
namespace Color.RealSliceDirectionControl
open FourGluonSeed RealSliceRationalDirections RealSliceChannelUnits RealSliceBounds
open RealSliceGeneric RealDirectionGeneric RealSliceCurrent SeedAngularCurrent PolynomialCurrentPath

def directionGuard (m J B : ℕ) : ℕ := 2*coordinateGuard m J B+3

theorem actual_direction_formula (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k)
    (m j J s B : ℕ) (hj : j ≤ J) (hs : s ≤ B) (i : Fin m) :
    ∃ v : Fin 4 → ℤ,
      (∀ μ, softDirections parentZ parentW j s m i μ=(v μ : ℝ)/4) ∧
      ∀ μ, |v μ| ≤ (2 : ℤ)^(directionGuard m J B) := by
  obtain ⟨v,hv,hvb⟩ := seed_rational_direction parentZ parentW m j J s B hj hs (.inr i.val)
    (by simp only [labelHeight]; omega)
  refine ⟨v,?_,hvb⟩
  intro μ
  have hd := congrFun (coordinates_direction parentZ parentW j (s : ℝ) m (softLabel m i)) μ
  simp only [softLabel,earlierLabel,Equiv.symm_apply_apply,Sum.map_inr,
    Complex.ofReal_natCast] at hd
  rw [hv μ] at hd
  have hr := congrArg Complex.re hd
  simpa only [SoftVertexLemma.complexify,Complex.div_ofNat_re,Complex.intCast_re,Complex.ofReal_re,softDirections,RealDirectionGeneric.softLabel] using hr

theorem actual_quarter_integral (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k)
    (m j J s B : ℕ) (hj : j ≤ J) (hs : s ≤ B) :
    ∀ i μ, ∃ z : ℤ, (4 : ℝ)*softDirections parentZ parentW j s m i μ=(z : ℝ) := by
  intro i μ
  obtain ⟨v,hv,_⟩ := actual_direction_formula parentZ parentW m j J s B hj hs i
  refine ⟨v μ,?_⟩
  rw [hv μ]
  ring

theorem actual_direction_bound (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k)
    (m j J s B : ℕ) (hj : j ≤ J) (hs : s ≤ B) :
    ∀ i μ, |softDirections parentZ parentW j s m i μ| ≤ (2 : ℝ)^(directionGuard m J B) := by
  intro i μ
  obtain ⟨v,hv,hvb⟩ := actual_direction_formula parentZ parentW m j J s B hj hs i
  have hb : |(v μ : ℝ)| ≤ (2 : ℝ)^(directionGuard m J B) := by exact_mod_cast hvb μ
  rw [hv μ,abs_div]
  rw [abs_of_pos (by norm_num : (0 : ℝ)<4)]
  have hp : (0 : ℝ) ≤ 2^(directionGuard m J B) := by positivity
  linarith

#print axioms actual_quarter_integral
#print axioms actual_direction_bound
end Color.RealSliceDirectionControl
