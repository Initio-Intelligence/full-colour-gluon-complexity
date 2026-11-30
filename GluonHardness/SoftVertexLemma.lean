import GluonHardness.SoftCurrentKernel
import GluonHardness.FourGluonSeed

/-! Exact leading external-leg cubic soft factor, with Ward premises explicit. -/
noncomputable section
namespace Color.SoftVertexLemma
open SoftCurrentKernel

theorem dot_symm (p q : C4) : dot p q = dot q p := by unfold dot; ring

theorem dot_add_left (p q r : C4) : dot (p+q) r = dot p r+dot q r := by
  simp only [dot,Pi.add_apply]
  ring

theorem dot_smul_left (a : ℂ) (p q : C4) : dot (a • p) q = a*dot p q := by
  simp only [dot,Pi.smul_apply,smul_eq_mul]
  ring

theorem dot_sub_left (p q r : C4) : dot (p-q) r = dot p r-dot q r := by
  simp only [dot,Pi.sub_apply]
  ring

theorem dot_neg_left (p q : C4) : dot (-p) q = -dot p q := by
  simp only [dot,Pi.neg_apply]
  ring

/-- The standard all-outgoing three-gluon Lorentz vertex contracted with three vectors.
Color, coupling, and common phase factors are not part of this tensor. -/
def cubic (p q r e f g : C4) : ℂ :=
  dot e f*dot (p-q) g + dot f g*dot (q-r) e + dot g e*dot (r-p) f

def complexify (p : FourGluonSeed.R4) : C4 := fun i => (p i : ℂ)

/-- Match the local soft tensor to the explicit Feynman vertex used for the seed. -/
theorem cubic_matches_seed_vertex (p q r e f g : FourGluonSeed.R4) :
    cubic (complexify p) (complexify q) (complexify r)
      (complexify e) (complexify f) (complexify g) =
      (FourGluonSeed.dot (FourGluonSeed.cubicCurrent p q r e f) g : ℂ) := by
  simp only [cubic,complexify,dot,FourGluonSeed.dot,FourGluonSeed.cubicCurrent,
    Pi.sub_apply]
  push_cast
  ring

def subleading (q e f g : C4) : ℂ :=
  -dot e f*dot q g + 2*dot f g*dot q e-dot g e*dot q f

theorem external_vertex_expansion (p q e f g : C4) (t : ℂ)
    (he : dot p e = 0) (hg : dot p g = 0) :
    cubic p (t • q) (-(p+t • q)) e f g =
      -2*dot p f*dot g e+t*subleading q e f g := by
  simp only [cubic,subleading,dot_sub_left,dot_add_left,dot_neg_left,dot_smul_left,he,hg]
  ring

theorem soft_propagator (p q : C4) (t : ℂ)
    (hp : dot p p = 0) (hq : dot q q = 0) :
    dot (p+t • q) (p+t • q) = 2*t*dot p q := by
  have hqp := dot_symm q p
  simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hp hq hqp ⊢
  linear_combination hp+t^2*hq+t*hqp

/-- Exact finite-t decomposition of the scaled external attachment.
It is a local vertex/propagator identity, not an arbitrary-tree soft theorem. -/
theorem scaled_attachment (p q e f g : C4) (t : ℂ)
    (hp : dot p p = 0) (hq : dot q q = 0)
    (he : dot p e = 0) (hg : dot p g = 0)
    (hpq : dot p q ≠ 0) (ht : t ≠ 0) :
    t*cubic p (t • q) (-(p+t • q)) e f g / dot (p+t • q) (p+t • q) =
      -(dot p f / dot p q)*dot g e+t*(subleading q e f g/(2*dot p q)) := by
  rw [external_vertex_expansion p q e f g t he hg, soft_propagator p q t hp hq]
  field_simp

#print axioms external_vertex_expansion
#print axioms soft_propagator
#print axioms scaled_attachment

theorem scaled_attachment_error (p q e f g : C4) (t : ℂ)
    (hp : dot p p = 0) (hq : dot q q = 0)
    (he : dot p e = 0) (hg : dot p g = 0)
    (hpq : dot p q ≠ 0) (ht : t ≠ 0) :
    ‖t*cubic p (t • q) (-(p+t • q)) e f g / dot (p+t • q) (p+t • q)+
      (dot p f / dot p q)*dot g e‖ = ‖t‖*‖subleading q e f g/(2*dot p q)‖ := by
  rw [scaled_attachment p q e f g t hp hq he hg hpq ht]
  have heq : -(dot p f / dot p q)*dot g e+t*(subleading q e f g/(2*dot p q))+
      (dot p f / dot p q)*dot g e = t*(subleading q e f g/(2*dot p q)) := by ring
  rw [heq,norm_mul]

#print axioms scaled_attachment_error
#print axioms cubic_matches_seed_vertex
end Color.SoftVertexLemma
