import GluonHardness.ScalarArrayAmplitude
import Mathlib.Algebra.Polynomial.Roots

/-! Exact amplitudes for arbitrary complex external polarization states. The
program itself runs once over complex scalars. The polynomial pencil is used
only in the proof that the circuit agrees with the complex diagram recursion. -/
noncomputable section
namespace Color.ComplexArrayAmplitude
open PhysicalRankArray ScalarArrayAmplitude TreeComplexAmplitude FourGluonSeed Polynomial
open scoped Polynomial
variable {n q : ℕ}

def realCurve (w : Wave ℂ q n) (t : ℝ) : Wave ℝ q n := fun i j μ =>
  (w i j μ).re+t*(w i j μ).im
def curve (w : Wave ℂ q n) (t : ℂ) : Wave ℂ q n := fun i j μ =>
  ((w i j μ).re:ℂ)+t*((w i j μ).im:ℂ)
def pencil (w : Wave ℂ q n) : Wave ℂ[X] q n := fun i j μ =>
  C ((w i j μ).re:ℂ)+Polynomial.X*C ((w i j μ).im:ℂ)
def channels (w : Wave ℂ q n) (a : Fin n → Fin q) (i : Fin n) (s : Fin 2) : R4 :=
  fun μ => if s=0 then (w i (some (a i)) μ).re else (w i (some (a i)) μ).im

def phase (n : ℕ) := -(Complex.I^(n-3))

theorem curve_real (w : Wave ℂ q n) (t : ℝ) (i : Fin n) (j : Option (Fin q)) (μ : Fin 4) :
    Complex.ofRealHom (realCurve w t i j μ)=curve w t i j μ := by simp [realCurve,curve]
theorem curve_at_I (w : Wave ℂ q n) : curve w Complex.I=w := by
  funext i j μ
  apply Complex.ext <;> simp [curve]

def programPoly (d : Legs q n) (w : Wave ℂ q n) (r : Fin n) (a : Fin n → Fin q) : ℂ[X] :=
  C (phase n) * scalar (C.comp Complex.ofRealHom) d (pencil w) r a

def diagramPoly (d : Legs q n) (w : Wave ℂ q n) (r : Fin n) (a : Fin n → Fin q) : ℂ[X] :=
  ∑ b : Fin n → Fin 2, (∏ i, if b i=0 then 1 else (Polynomial.X : ℂ[X])) *
    C (TreeAmplitudeModel.amplitude d.p (fun i => channels w a i (b i))
      (fun i => d.color i (some (a i))) r)

theorem eval_program (d : Legs q n) (w : Wave ℂ q n) (r : Fin n) (a : Fin n → Fin q) (t : ℂ) :
    (programPoly d w r a).eval t = phase n * scalar Complex.ofRealHom d (curve w t) r a := by
  rw [programPoly,eval_mul,eval_C]
  apply congrArg (phase n * ·)
  exact scalar_map (evalRingHom t) _ _ (by intro x; simp) d _ _
    (by intro i j μ; simp [pencil,curve]; ring) r a

theorem eval_diagram (d : Legs q n) (w : Wave ℂ q n) (r : Fin n) (a : Fin n → Fin q) (t : ℂ) :
    (diagramPoly d w r a).eval t = complexAmplitude d.p (fun i => curve w t i (some (a i)))
      (fun i => d.color i (some (a i))) r := by
  let e := channels w a
  let z := fun (_ : Fin n) (s : Fin 2) => if s=0 then (1:ℂ) else t
  have h (i : Fin n) : curve w t i (some (a i)) = ∑ b : Fin 2,z i b • lift (e i b) := by
    funext μ
    simp [curve,z,e,channels,lift,Fin.sum_univ_two]
  rw [show (fun i => curve w t i (some (a i))) = _ from funext h,complexAmplitude_expansion]
  simp only [diagramPoly,eval_finsetSum,eval_mul,eval_C,eval_prod,TreeHelicityTransform.coefficientAmplitude]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : b i=0 <;> simp [z,hi]

theorem scalar_complex (d : Legs q n) (w : Wave ℂ q n) (hn : 3≤n) (r : Fin n) (a : Fin n → Fin q) :
    phase n * scalar Complex.ofRealHom d w r a =
      complexAmplitude d.p (fun i => w i (some (a i))) (fun i => d.color i (some (a i))) r := by
  have hp : programPoly d w r a=diagramPoly d w r a := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro t ⟨u,rfl⟩
    change (programPoly d w r a).eval (u:ℂ)=(diagramPoly d w r a).eval (u:ℂ)
    rw [eval_program,eval_diagram]
    have h := scalar_map Complex.ofRealHom (RingHom.id ℝ) Complex.ofRealHom (fun _ => rfl)
      d (realCurve w u) (curve w (u:ℂ)) (curve_real w u) r a
    rw [←h]
    have he : (fun i => curve w (u:ℂ) i (some (a i))) =
        fun i => lift (realCurve w u i (some (a i))) := by
      funext i μ; exact (curve_real w u i _ μ).symm
    rw [he,complexAmplitude_lift]
    exact scalar_real d (realCurve w u) hn r a
  have h := congrArg (Polynomial.eval Complex.I) hp
  simpa only [eval_program,eval_diagram,curve_at_I] using h

end Color.ComplexArrayAmplitude
