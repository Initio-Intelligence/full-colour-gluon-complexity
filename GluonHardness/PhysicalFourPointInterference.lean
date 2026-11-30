import GluonHardness.FourGluonInterference
import GluonHardness.TreeLorentzCovariance
import GluonHardness.TreeComplexAmplitude
import GluonHardness.TreeWard

/-! Direct fixed-helicity evaluation of the four Feynman diagrams on the
written interference kinematics, retaining the common normalization. -/
noncomputable section
namespace Color.PhysicalFourPointInterference
open FourGluonSeed FourGluonInterference TreeAmplitudeModel TreeComplexAmplitude
open DipoleWordBounds DepolarizationMixing TreeHelicityTransform

def rotate : R4 →ₗ[ℝ] R4 where
  toFun v := ![v 0,v 1,-v 3,v 2]
  map_add' x y := by funext i; fin_cases i <;> simp [add_comm]
  map_smul' t x := by funext i; fin_cases i <;> simp

theorem rotation_metric (x y : R4) : dot (rotate x) (rotate y)=dot x y := by
  simp [rotate,dot,Matrix.cons_val_two,Matrix.cons_val_three]; ring

theorem rotation_momenta : (fun i => rotate (momentum i))=momenta := by
  funext i μ; fin_cases i <;> fin_cases μ <;> norm_num [rotate,momentum,momenta]

def basis (i : Fin 4) (b : Fin 2) := rotate (polarization i b)
def labels : Fin 4 → Fin 2 := ![0,1,0,1]
def wave (i : Fin 4) := PhysicalPolarizationCompleteness.helicityVector (basis i) (labels i)

private def tuple : (Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ Polarizations where
  toFun p := ![p.1,p.2.1,p.2.2.1,p.2.2.2]
  invFun h := (h 0,h 1,h 2,h 3)
  left_inv p := by rcases p with ⟨i,j,k,l⟩; rfl
  right_inv h := by funext i; fin_cases i <;> rfl

private def numerator (i : Fin 4) (b : Fin 2) : ℂ :=
  if b=0 then 1 else if labels i=0 then Complex.I else -Complex.I

private theorem coefficient_formula (i : Fin 4) (b : Fin 2) :
    TreeHelicityTransform.coefficient (labels i) b = numerator i b / (Real.sqrt 2 : ℂ) := by
  fin_cases i <;> fin_cases b <;> norm_num [TreeHelicityTransform.coefficient,
    PhysicalPolarizationCompleteness.helicity,numerator,labels,Matrix.cons_val_two,Matrix.cons_val_three]

private theorem total_coefficient :
    (∑ h : Polarizations, (∏ i,TreeHelicityTransform.coefficient (labels i) (h i)) *
      (SeedMassExact.coefficient h:ℂ))= -4 := by
  have hroot : ((Real.sqrt 2:ℝ):ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hpow : ((Real.sqrt 2:ℝ):ℂ)^4=4 := by rw [show 4=2*2 by decide,pow_mul,hroot]; norm_num
  have hnum : (∑ h : Polarizations, (∏ i,numerator i (h i))*(SeedMassExact.coefficient h:ℂ))= -16 := by
    rw [←tuple.sum_comp]
    simp [Fintype.sum_prod_type,Fin.sum_univ_two,Fin.prod_univ_four,tuple,numerator,
      SeedMassExact.coefficient,labels,Matrix.cons_val_two,Matrix.cons_val_three]
    norm_num [Complex.I_sq]
  simp only [coefficient_formula,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,hpow,div_mul_eq_mul_div,←Finset.sum_div,hnum]
  norm_num

theorem physical_amplitude (c : StateConfiguration 4) :
    complexAmplitude momenta wave c 0 =
      -2*((cs c:ℂ)*ordered 1 2+(ct c:ℂ)*ordered 2 1) := by
  change complexAmplitude momenta (fun i => PhysicalPolarizationCompleteness.helicityVector (basis i) (labels i)) c 0 = _
  rw [complexAmplitude_helicity]
  unfold helicityAmplitude coefficientAmplitude
  have hv (h : Polarizations) : amplitude momenta (fun i => basis i (h i)) c 0 =
      -Complex.I * ((SeedMassExact.coefficient h:ℂ)*(colorFactor c 0 2 1 3+colorFactor c 0 3 1 2:ℝ)) := by
    rw [←rotation_momenta]
    unfold basis
    rw [TreeLorentzCovariance.amplitude_map rotate rotation_metric,amplitude_four_eq,
      feynmanAmplitude_eq,SeedMassExact.stripped_eq]
    push_cast
    rfl
  simp_rw [hv]
  have he (x y k : ℂ) : x*(-Complex.I*(y*k))=(x*y)*(-Complex.I*k) := by ring
  simp_rw [he,←Finset.sum_mul,total_coefficient]
  have hj := TreeWard.jacobi_pair (c 0) (c 1) (c 2) (c 3)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib] at hj
  change cs c - ct c + colorFactor c 0 3 1 2=0 at hj
  rw [show colorFactor c 0 3 1 2=ct c-cs c by linarith,ordered_values.1,ordered_values.2]
  change _*( -Complex.I*(((ct c+(ct c-cs c):ℝ):ℂ))) = _
  push_cast
  ring

theorem normalized_sum :
    (∑ c,Complex.normSq (complexAmplitude momenta wave c 0 / (-2)))=864 := by
  simpa [physical_amplitude] using example_interference.2.2


/-- Orientation of the circular state relative to the spatial flight
direction p⃗/p⁰, accounting for the crossed incoming momenta. -/
def helicitySign (i : Fin 4) : ℝ :=
  let u := basis i 0
  let v := basis i 1
  let p := momenta i
  (if labels i=0 then 1 else -1) *
    ((u 2*v 3-u 3*v 2)*p 1+(u 3*v 1-u 1*v 3)*p 2+(u 1*v 2-u 2*v 1)*p 3)/p 0

theorem helicity_signs : ∀ i,helicitySign i=if i=0 ∨ i=1 then -1 else 1 := by
  intro i
  fin_cases i <;> norm_num [helicitySign,basis,rotate,labels,momenta,polarization,
    Matrix.cons_val_two,Matrix.cons_val_three]

theorem tree_sum : (∑ c,Complex.normSq (complexAmplitude momenta wave c 0))=3456 := by
  simp only [physical_amplitude,Complex.normSq_mul,←Finset.mul_sum,example_interference.2.2]
  norm_num [Complex.normSq_apply]

end Color.PhysicalFourPointInterference
