import GluonHardness.TreeSoftLocal
import GluonHardness.TreeCurrentContinuity

/-! External-channel soft limits along continuous on-shell recoil data. -/
noncomputable section
namespace Color.TreeSoftLimit
open FourGluonSeed TreeAmplitudeModel TreeSoftLocal TreeCurrentContinuity TreePartitions
open Filter Topology

theorem continuousAt_remainder (q E : R4) (B H : ℝ → R4)
    (hB : ContinuousAt B 0) (hH : ContinuousAt H 0) :
    ContinuousAt (fun t => remainder q (B t) E (H t)) 0 := by
  have hBE := continuousAt_dot B (fun _ => E) 0 hB continuousAt_const
  have hqH := continuousAt_dot (fun _ => q) H 0 continuousAt_const hH
  have hEH := continuousAt_dot (fun _ => E) H 0 continuousAt_const hH
  have hqB := continuousAt_dot (fun _ => q) B 0 continuousAt_const hB
  have hBH := continuousAt_dot B H 0 hB hH
  exact (((continuousAt_const.mul hBE).mul hqH).sub
    ((continuousAt_const.mul hEH).mul hqB)).add (hBH.mul continuousAt_const)

/-- A local soft limit with a moving complementary current; finite-t transversality
uses p(t)+tq. The next theorem supplies it from the actual proved tree Ward identity. -/
theorem moving_vertex_limit (a b c : ColorIndex) (p B H : ℝ → R4) (q E : R4)
    (hp : ContinuousAt p 0) (hB : ContinuousAt B 0) (hH : ContinuousAt H 0)
    (hq : dot q q = 0) (hpq : dot (p 0) q ≠ 0)
    (hdata : ∀ᶠ t in 𝓝 (0 : ℝ), dot (p t) (p t) = 0 ∧
      dot (p t) (B t) = 0 ∧ dot (p t+t • q) (H t) = 0) :
    Tendsto (fun t : ℝ => t * dot E (cubicVertex a b c (p t) (-(p t+t • q)) (B t)
      ((dot (p t+t • q) (p t+t • q))⁻¹ • H t))) (𝓝[≠] 0)
      (𝓝 (structureConstant a b c * (dot (p 0) E / dot (p 0) q * dot (B 0) (H 0)))) := by
  have hPE := continuousAt_dot p (fun _ => E) 0 hp continuousAt_const
  have hPQ := continuousAt_dot p (fun _ => q) 0 hp continuousAt_const
  have hBH := continuousAt_dot B H 0 hB hH
  have hrem := continuousAt_remainder q E B H hB hH
  have hcont : ContinuousAt (fun t : ℝ => structureConstant a b c *
      (dot (p t) E / dot (p t) q * dot (B t) (H t) +
        t*(remainder q (B t) E (H t)/(2*dot (p t) q)))) 0 :=
    continuousAt_const.mul (((hPE.div hPQ hpq).mul hBH).add
      (continuousAt_id.mul (hrem.div (continuousAt_const.mul hPQ) (mul_ne_zero (by norm_num) hpq))))
  have heq : (fun t : ℝ => t * dot E (cubicVertex a b c (p t) (-(p t+t • q)) (B t)
      ((dot (p t+t • q) (p t+t • q))⁻¹ • H t))) =ᶠ[𝓝[≠] 0]
      (fun t => structureConstant a b c *
        (dot (p t) E / dot (p t) q * dot (B t) (H t) +
          t*(remainder q (B t) E (H t)/(2*dot (p t) q)))) := by
    have hne : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
    filter_upwards [hdata.filter_mono nhdsWithin_le_nhds,
      (hPQ.eventually_ne hpq).filter_mono nhdsWithin_le_nhds,hne] with t ht hpqt htn
    exact scaled_colored_vertex a b c (p t) q (B t) E (H t) t
      ht.1 hq ht.2.1 ht.2.2 hpqt htn
  apply Tendsto.congr' heq.symm
  simpa only [zero_mul,add_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- External-pole soft limit with the complementary current given by the actual
finite tree sum. No composite-current Ward premise occurs in this theorem. -/
theorem actual_current_vertex_limit {n : ℕ} (p ε : ℝ → Fin n → R4)
    (colors : Fin n → ColorIndex) (S : Finset (Fin n)) (a b c : ColorIndex)
    (hard B : ℝ → R4) (q E : R4)
    (hp : ContinuousAt p 0) (hε : ContinuousAt ε 0)
    (hHard : ContinuousAt hard 0) (hB : ContinuousAt B 0)
    (hq : dot q q = 0) (hpq : dot (hard 0) q ≠ 0)
    (hR : TreeWardTheorem.InternalChannelsRegular (p 0) S)
    (hdata : ∀ᶠ t in 𝓝 (0 : ℝ),
      (∀ i ∈ S, dot (p t i) (p t i) = 0 ∧ dot (p t i) (ε t i) = 0) ∧
      subsetMomentum (p t) S = -(hard t+t • q) ∧
      dot (hard t) (hard t) = 0 ∧ dot (hard t) (B t) = 0) :
    Tendsto (fun t : ℝ => t * dot E (cubicVertex a b c (hard t) (-(hard t+t • q)) (B t)
      ((dot (hard t+t • q) (hard t+t • q))⁻¹ •
        amputatedCurrent (p t) (ε t) colors S c))) (𝓝[≠] 0)
      (𝓝 (structureConstant a b c *
        (dot (hard 0) E / dot (hard 0) q * dot (B 0) (amputatedCurrent (p 0) (ε 0) colors S c)))) := by
  have hH := continuousAt_pi.mp (amputatedCurrent_continuousAt p ε colors 0 hp hε S hR) c
  apply moving_vertex_limit a b c hard B _ q E hHard hB hH hq hpq
  filter_upwards [hdata,eventually_internal_regular p 0 hp S hR] with t ht hRt
  refine ⟨ht.2.2.1,ht.2.2.2,?_⟩
  have hw := (TreeWardTheorem.currents_transverse (p t) (ε t) colors S
    (fun i hi => (ht.1 i hi).1) (fun i hi => (ht.1 i hi).2) hRt).1 c
  rw [ht.2.1] at hw
  have hn (P J : R4) : dot (-P) J = -dot P J := by
    simp only [dot,Pi.neg_apply]
    ring
  rw [hn,neg_eq_zero] at hw
  exact hw

#print axioms moving_vertex_limit
#print axioms actual_current_vertex_limit
end Color.TreeSoftLimit
