import GluonHardness.NormalizedAmplitudeModel

/-! Identify a quantitative expression value with an independently established limit. -/
noncomputable section
namespace LimitErrorIdentification
open Filter Topology

theorem value_eq {α : Type*} {l : Filter α} [NeBot l]
    (f u : α → ℝ) (L G C : ℝ) (hf : Tendsto f l (𝓝 L)) (hu : Tendsto u l (𝓝 0))
    (hb : ∀ᶠ x in l, |f x-G| ≤ C*|u x|) : L=G := by
  have hleft : Tendsto (fun x => |f x-G|) l (𝓝 |L-G|) := (hf.sub tendsto_const_nhds).abs
  have hright : Tendsto (fun x => C*|u x|) l (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hu.abs
  have hle := le_of_tendsto_of_tendsto hleft hright hb
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))

theorem error_to_limit {α : Type*} {l : Filter α} [NeBot l]
    (f u : α → ℝ) (L G C : ℝ) (hf : Tendsto f l (𝓝 L)) (hu : Tendsto u l (𝓝 0))
    (hb : ∀ᶠ x in l, |f x-G| ≤ C*|u x|) (x : α) (hx : |f x-G| ≤ C*|u x|) :
    |f x-L| ≤ C*|u x| := by rw [value_eq f u L G C hf hu hb]; exact hx

#print axioms value_eq
#print axioms error_to_limit
end LimitErrorIdentification
