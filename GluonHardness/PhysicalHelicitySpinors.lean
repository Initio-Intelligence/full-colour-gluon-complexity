import GluonHardness.RealNullSpinors
import GluonHardness.PhysicalSeparatedVertices
import GluonHardness.TreeInclusiveBasis

noncomputable section
namespace Color.PhysicalHelicitySpinors
open FourGluonSeed TreeComplexAmplitude PhysicalSeparatedVertices ProjectedColorChain RealNullSpinors SpinorEikonal
open scoped ComplexConjugate
abbrev S := RealNullSpinors.Spinor
def bar (u : S) : S := fun i => conj (u i)
def conjugate (B : C4) : C4 := fun i => conj (B i)
/-- Inverse of the Pauli-matrix identification in signature (+---). -/
def dyad (u v : S) : C4 :=
  ![(u 0*v 0+u 1*v 1)/2,(u 0*v 1+u 1*v 0)/2,
    Complex.I*(u 0*v 1-u 1*v 0)/2,(u 0*v 0-u 1*v 1)/2]

theorem dot_dyad (u v x y : S) : cdot (dyad u v) (dyad x y)=bracket u x*bracket v y/2 := by
  apply Complex.ext <;> simp [cdot,dyad,bracket,Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im,
    Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

theorem dyad_conj (u v : S) : conjugate (dyad u v)=dyad (bar v) (bar u) := by
  funext i; fin_cases i <;> simp [conjugate,dyad,bar,Complex.conj_I,map_ofNat,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

theorem real_momentum (u : S) : lift (momentumOf u)=dyad u (bar u) := by
  funext μ
  fin_cases μ <;> apply Complex.ext <;> simp [lift,momentumOf,dyad,bar,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.div_ofNat_re,Complex.div_ofNat_im,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

def plus (q u : S) : C4 := (rootTwo/bracket q u) • dyad q (bar u)
def minus (q u : S) : C4 := conjugate (plus q u)

theorem conj_bracket (q u : S) : conj (bracket q u)=bracket (bar q) (bar u) := by simp [bracket,bar]
theorem conj_rootTwo : conj rootTwo=rootTwo := by simp [rootTwo]
theorem minus_eq (q u : S) : minus q u=(rootTwo/bracket (bar q) (bar u)) • dyad u (bar q) := by
  have hh := dyad_conj q (bar u)
  have hb : bar (bar u)=u := by funext i; simp [bar]
  rw [hb] at hh
  funext i
  change conj ((rootTwo/bracket q u)*(dyad q (bar u) i))=_
  rw [map_mul,map_div₀,conj_bracket,conj_rootTwo]
  exact congrArg _ (congrFun hh i)

theorem plus_null (q u : S) : cdot (plus q u) (plus q u)=0 := by
  rw [plus,dot_scale,dot_dyad]; simp [bracket,mul_comm]

theorem plus_unit (q u : S) (h : bracket q u≠0) : cdot (plus q u) (minus q u)= -1 := by
  rw [minus_eq,plus,dot_scale,dot_dyad]
  have hh : bracket (bar q) (bar u)≠0 := by rwa [←conj_bracket,map_ne_zero]
  have ha : bracket (bar u) (bar q)= -bracket (bar q) (bar u) := by unfold bracket; ring
  rw [ha]; field_simp [h,hh]; linear_combination -rootTwo_sq

theorem transverse (e : ℝ) (q u : S) : cdot (lift (e • momentumOf u)) (plus q u)=0 := by
  have h : lift (e • momentumOf u)=(e:ℂ) • dyad u (bar u) := by rw [←real_momentum]; funext i; simp [lift]
  rw [h,plus,dot_scale,dot_dyad]; simp [bracket,mul_comm]

def frame (B : C4) : Fin 2 → R4 := fun a i =>
  if a=0 then Real.sqrt 2 * (B i).re else Real.sqrt 2 * (B i).im

theorem helicity_frame (B : C4) (a : Fin 2) :
    PhysicalPolarizationCompleteness.helicityVector (frame B) a=if a=0 then B else conjugate B := by
  have ht : ((Real.sqrt 2:ℝ):ℂ)≠0 := rootTwo_ne_zero
  have h₀ (z : ℂ) : (z.re:ℂ)+Complex.I*(z.im:ℂ)=z := by rw [mul_comm]; exact Complex.re_add_im z
  have h₁ (z : ℂ) : (z.re:ℂ)-Complex.I*(z.im:ℂ)=conj z := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  fin_cases a <;> funext i <;>
    simp [PhysicalPolarizationCompleteness.helicityVector,PhysicalPolarizationCompleteness.helicity,frame,conjugate] <;>
    field_simp [ht] <;> first | exact h₀ _ | exact h₁ _ | linear_combination (Real.sqrt 2:ℂ)*h₀ (B i) | linear_combination (Real.sqrt 2:ℂ)*h₁ (B i)

theorem physical_frame (p : R4) (B : C4) (ht : cdot (lift p) B=0)
    (hn : cdot B B=0) (hu : cdot B (conjugate B)= -1) :
    (∀ a,dot p (frame B a)=0) ∧ (∀ a b,dot (frame B a) (frame B b)= -(if a=b then 1 else 0)) := by
  have hr := congrArg Complex.re hn
  have hi := congrArg Complex.im hn
  have hnorm := congrArg Complex.re hu
  have hrp := congrArg Complex.re ht
  have hip := congrArg Complex.im ht
  simp only [cdot,conjugate,lift,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.zero_re,Complex.zero_im,Complex.neg_re,Complex.one_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero] at *
  constructor
  · intro a; fin_cases a <;> simp [dot,frame] <;> first | linear_combination Real.sqrt 2 * hrp | linear_combination Real.sqrt 2 * hip
  · intro a b; fin_cases a <;> fin_cases b <;> simp [dot,frame] <;> ring_nf <;>
      simp only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] <;> linarith

theorem basis {n} (u q : Fin n → S) (e : Fin n → ℝ) (h : ∀ i,bracket (q i) (u i)≠0) :
    TreeInclusiveBasis.PhysicalBasis (fun i => e i • momentumOf (u i)) (fun i => frame (plus (q i) (u i))) := by
  intro i; exact physical_frame _ _ (transverse ..) (plus_null ..) (plus_unit _ _ (h i))

end Color.PhysicalHelicitySpinors
