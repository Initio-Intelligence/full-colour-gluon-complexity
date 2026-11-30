import GluonHardness.MHVMixedChart
import GluonHardness.PhysicalDDMDecomposition

noncomputable section
namespace Color.MHVPlaneTrees
open FourGluonSeed (R4)
open TreeAmplitudeModel TreeComplexAmplitude PhysicalColorWordExpansion PhysicalSeparatedVertices
open PhysicalHelicitySpinors MHVSpinorVertices
abbrev Spin := RealNullSpinors.Spinor
def Plane (q : Spin) (B : C4) := ∃ d,B=dyad q d

theorem plane_scale (q : Spin) (s : ℂ) {B : C4} (h : Plane q B) : Plane q (s • B) := by
  obtain ⟨d,rfl⟩ := h; exact ⟨s • d,(dyad_scale ..).symm⟩
theorem plane_zero (q : Spin) : Plane q 0 := by
  simpa using plane_scale q 0 (show Plane q (dyad q q) from ⟨q,rfl⟩)

/-- Closure of the common-reference plane uses no transversality assumption
on internal currents. -/
theorem plane_cubic (q : Spin) (p r : R4) {B C : C4} (hb : Plane q B) (hc : Plane q C) :
    Plane q (cubic p r B C) := by
  obtain ⟨b,rfl⟩ := hb; obtain ⟨c,rfl⟩ := hc
  let x := cdot (dyad q b) (lift (r-(-(p+r))))
  let y := cdot (dyad q c) (lift ((-(p+r))-p))
  refine ⟨x • c+y • b,?_⟩
  rw [dyad_add,dyad_scale,dyad_scale]
  funext μ; simp [cubic,dot_dyad,Pi.smul_apply,smul_eq_mul,x,y]

theorem cubic_flip (p r : R4) (B C : C4) : cubic r p C B= -cubic p r B C := by
  funext μ; simp only [cubic,cdot,lift,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Complex.ofReal_sub,
    Complex.ofReal_add,Complex.ofReal_neg]; ring

def embed {n} : Shape (Fin n) → TreeAmplitudeModel.Tree n
  | .leaf i => .leaf i
  | .join t u => .cubic (embed t) (embed u)
@[simp] theorem embed_labels {n} (t : Shape (Fin n)) : (embed t).leaves=labels t := by
  induction t <;> simp [embed,Tree.leaves,labels, *]

def shape {n} : TreeAmplitudeModel.Tree n → Shape (Fin n)
  | .leaf i => .leaf i
  | .cubic t u => .join (shape t) (shape u)
  | .quartic t u v => .join (shape t) (.join (shape u) (shape v))
@[simp] theorem shape_embed {n} (s : Shape (Fin n)) : shape (embed s)=s := by induction s <;> simp [shape,embed, *]

def kinematic {n} (p : Fin n → R4) (ε : Fin n → C4) : TreeAmplitudeModel.Tree n → Bool → C4
  | .leaf i,_ => ε i
  | .quartic _ _ _,_ => 0
  | .cubic t u,amp =>
    let B := cubic (t.momentum p) (u.momentum p) (kinematic p ε t false) (kinematic p ε u false)
    if amp then B else ((propagator p (.cubic t u):ℝ):ℂ) • B

theorem kinematic_plane {n} (q : Spin) (p : Fin n → R4) (ε : Fin n → C4)
    (t : TreeAmplitudeModel.Tree n) (amp : Bool) (h : ∀ i∈t.leaves,Plane q (ε i)) : Plane q (kinematic p ε t amp) := by
  induction t generalizing amp with
  | leaf i => exact h i (by simp [Tree.leaves])
  | quartic _ _ _ _ _ _ => exact plane_zero _
  | cubic t u ht hu =>
    have h₁ := ht false (fun i hi => h i (List.mem_append_left _ hi))
    have h₂ := hu false (fun i hi => h i (List.mem_append_right _ hi))
    cases amp
    · exact plane_scale _ _ (plane_cubic _ _ _ h₁ h₂)
    · exact plane_cubic _ _ _ h₁ h₂

theorem pure_scale (x : PhysicalColorLieWords.Ket) (a : ℝ) (B : C4) :
    a • pureCurrent x B=pureCurrent x ((a:ℂ) • B) := by
  funext i μ; simp only [pureCurrent,Pi.smul_apply,smul_eq_mul,Complex.real_smul]; ring

theorem pure_zero (x : PhysicalColorLieWords.Ket) : pureCurrent x 0=0 := by funext i; simp [pureCurrent]

theorem physical {n} (q : Spin) (p : Fin n → R4) (ε : Fin n → C4) (c : Fin n → ColorIndex)
    (t : TreeAmplitudeModel.Tree n) (amp : Bool) (h : ∀ i∈t.leaves,Plane q (ε i)) :
    (if amp then amputated p ε c t else current p ε c t)=
      pureCurrent (color c (shape t)) (kinematic p ε t amp) := by
  induction t generalizing amp with
  | leaf i => cases amp <;> exact funext (fun a => (basis_leaf (c i) a (ε i)).symm)
  | cubic t u ht hu =>
    have h₁ := ht false (fun i hi => h i (List.mem_append_left _ hi))
    have h₂ := hu false (fun i hi => h i (List.mem_append_right _ hi))
    simp only [Bool.false_eq_true,ite_false] at h₁ h₂
    cases amp <;> simp only [Bool.false_eq_true,ite_false,ite_true,current,amputated,kinematic,h₁,h₂,
      two,pure_scale,propagator,shape,color]
  | quartic t u v ht hu hv =>
    have H₁ (i) (hi : i∈t.leaves) := h i (List.mem_append_left _ (List.mem_append_left _ hi))
    have H₂ (i) (hi : i∈u.leaves) := h i (List.mem_append_left _ (List.mem_append_right _ hi))
    have H₃ (i) (hi : i∈v.leaves) := h i (List.mem_append_right _ hi)
    have h₁ := ht false H₁; have h₂ := hu false H₂; have h₃ := hv false H₃
    simp only [Bool.false_eq_true,ite_false] at h₁ h₂ h₃
    obtain ⟨b,hb⟩ := kinematic_plane q p ε t false H₁
    obtain ⟨d,hd⟩ := kinematic_plane q p ε u false H₂
    obtain ⟨e,he⟩ := kinematic_plane q p ε v false H₃
    obtain ⟨hF,hS,hT⟩ := contacts q b d e
    cases amp <;> simp only [Bool.false_eq_true,ite_false,ite_true,current,amputated,kinematic,h₁,h₂,h₃,
      three,hb,hd,he,hF,hS,hT,pure_zero,add_zero,smul_zero]

theorem nonbinary_zero {n} (p : Fin n → R4) (ε : Fin n → C4) (t : TreeAmplitudeModel.Tree n) (amp : Bool)
    (h : embed (shape t)≠t) : kinematic p ε t amp=0 := by
  induction t generalizing amp with
  | leaf i => exact (h rfl).elim
  | quartic _ _ _ _ _ _ => rfl
  | cubic t u ht hu =>
    have H : embed (shape t)≠t ∨ embed (shape u)≠u := by
      by_contra! H; exact h (by simp [shape,embed,H])
    have hz : cubic (t.momentum p) (u.momentum p) (kinematic p ε t false) (kinematic p ε u false)=0 := by
      rcases H with H|H
      · rw [ht false H]; funext i; simp [cubic,cdot]
      · rw [hu false H]; funext i; simp [cubic,cdot]
    cases amp <;> simp [kinematic,hz]

end Color.MHVPlaneTrees
