import GluonHardness.MetricCurrentEvolution
import GluonHardness.SoftVertexLemma

/-! The actual four-gluon seed instantiates the retained metric-current limit. -/
noncomputable section
namespace Color.SeedAngularCurrent
open SoftCurrentKernel AngularCurrentLimit MetricCurrentEvolution ColorConservation
open DipoleWordBounds Filter
open scoped Topology

def hardZ : Fin 4 → ℂ := ![Complex.I,-Complex.I,1,-1]
def hardW : Fin 4 → ℂ := fun i => star (hardZ i)

theorem hardZ_injective : Function.Injective hardZ := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [hardZ,Complex.ext_iff] <;> norm_num at *

theorem hardW_injective : Function.Injective hardW := by
  intro i j hij
  apply hardZ_injective
  exact star_injective hij

/-- Future-direction rescaling matches the explicit hard coordinates. -/
theorem hard_directions (i : Fin 4) :
    direction (hardZ i) (hardW i) =
      (if i.val < 2 then (-2 : ℂ) else 2) • SoftVertexLemma.complexify (FourGluonSeed.momentum i) := by
  ext μ
  fin_cases i <;> fin_cases μ <;>
    norm_num [direction,hardZ,hardW,SoftVertexLemma.complexify,FourGluonSeed.momentum,
      Pi.smul_apply,smul_eq_mul] <;> ring_nf <;> norm_num [Complex.I_sq]

/-- No arbitrary density or color-conservation premise remains in this current-level instantiation. -/
theorem seed_scaled_metric_limit (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (n : ℕ) :
    Tendsto (fun u => ((2 : ℂ)^n*u^(n*(n+1))) •
      metricEvolution hardZ hardW parentZ parentW FourGluonSeed.seed n u)
      (𝓝[≠] 0) (𝓝 (selectedEvolution parentZ parentW FourGluonSeed.seed n)) :=
  scaled_metricEvolution_tendsto hardZ hardW parentZ parentW FourGluonSeed.seed
    seed_color_conservation hardZ_injective hardW_injective n

#print axioms hardZ_injective
#print axioms hardW_injective
#print axioms hard_directions
#print axioms seed_scaled_metric_limit
end Color.SeedAngularCurrent
