import GluonHardness.TreeWardTheorem

/-! Exact external-pole algebra with a moving complementary current. The Ward
condition is (p+t q)·H=0, not the generally false finite-t condition p·H=0. -/
noncomputable section
namespace Color.TreeSoftLocal
open FourGluonSeed TreeAmplitudeModel

def remainder (q B E H : R4) : ℝ :=
  2*dot B E*dot q H - 2*dot E H*dot q B + dot B H*dot q E

set_option maxHeartbeats 1000000 in
/-- Root-soft cubic contraction with the exact complementary-current Ward condition. -/
theorem soft_vertex_expansion (p q B E H : R4) (t : ℝ)
    (hB : dot p B = 0) (hH : dot (p+t • q) H = 0) :
    dot E (cubicCurrent p (-(p+t • q)) (t • q) B H) =
      2*dot p E*dot B H+t*remainder q B E H := by
  simp only [dot,cubicCurrent,remainder,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,
    Pi.smul_apply,smul_eq_mul] at hB hH ⊢
  linear_combination (norm := (simp only [dot]; ring)) -(dot E H)*hB - (dot B E)*hH

/-- The actual massless external channel, including the moving hard momentum. -/
theorem external_channel (p q : R4) (t : ℝ)
    (hp : dot p p = 0) (hq : dot q q = 0) :
    dot (p+t • q) (p+t • q) = 2*t*dot p q := by
  simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hp hq ⊢
  linear_combination hp+t^2*hq

theorem scaled_soft_vertex (p q B E H : R4) (t : ℝ)
    (hp : dot p p = 0) (hq : dot q q = 0)
    (hB : dot p B = 0) (hH : dot (p+t • q) H = 0)
    (hpq : dot p q ≠ 0) (ht : t ≠ 0) :
    t * dot E (cubicCurrent p (-(p+t • q)) (t • q) B H) /
      dot (p+t • q) (p+t • q) =
      dot p E / dot p q * dot B H + t*(remainder q B E H/(2*dot p q)) := by
  rw [soft_vertex_expansion p q B E H t hB hH,external_channel p q t hp hq]
  field_simp

/-- The exact same identity for the actual colored root vertex and propagator. -/
theorem scaled_colored_vertex (a b c : ColorIndex) (p q B E H : R4) (t : ℝ)
    (hp : dot p p = 0) (hq : dot q q = 0)
    (hB : dot p B = 0) (hH : dot (p+t • q) H = 0)
    (hpq : dot p q ≠ 0) (ht : t ≠ 0) :
    t * dot E (cubicVertex a b c p (-(p+t • q)) B
      ((dot (p+t • q) (p+t • q))⁻¹ • H)) =
    structureConstant a b c *
      (dot p E / dot p q * dot B H + t*(remainder q B E H/(2*dot p q))) := by
  have he : -(p + -(p+t • q)) = t • q := by
    funext μ
    simp only [Pi.neg_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  unfold cubicVertex
  rw [cubicCurrent_smul_right,smul_smul,dot_smul_right,he,f_cyclic b c a]
  have hh := scaled_soft_vertex p q B E H t hp hq hB hH hpq ht
  linear_combination structureConstant a b c*hh

/-- The amplitude convention has a common minus sign relative to the adjoint
soft current. It cancels from the outer-product density; it is explicit here. -/
theorem soft_phase_adjoint (n : ℕ) (hn : 3 ≤ n) (a b c : ColorIndex) (w x : ℝ) :
    -(Complex.I^((n+1)-3)) * (structureConstant a b c*w*x : ℂ) =
      -AdjointColor.adjointMatrix a b c * (w : ℂ) *
        (-(Complex.I^(n-3)) * (x : ℂ)) := by
  have he : (n+1)-3 = (n-3)+1 := by omega
  rw [he,pow_succ,AdjointColor.adjointMatrix_eq]
  unfold structureConstant
  push_cast
  ring

theorem scaled_soft_vertex_error (p q B E H : R4) (t : ℝ)
    (hp : dot p p = 0) (hq : dot q q = 0)
    (hB : dot p B = 0) (hH : dot (p+t • q) H = 0)
    (hpq : dot p q ≠ 0) (ht : t ≠ 0) :
    |t * dot E (cubicCurrent p (-(p+t • q)) (t • q) B H) /
      dot (p+t • q) (p+t • q) - dot p E / dot p q * dot B H| =
      |t| * |remainder q B E H/(2*dot p q)| := by
  rw [scaled_soft_vertex p q B E H t hp hq hB hH hpq ht]
  rw [add_sub_cancel_left,abs_mul]

#print axioms soft_vertex_expansion
#print axioms scaled_colored_vertex
#print axioms soft_phase_adjoint
#print axioms scaled_soft_vertex_error
end Color.TreeSoftLocal
