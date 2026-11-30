import GluonHardness.SeedMassBound

/-! Exact normalization of the actual physical four-gluon seed. -/
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Color.SeedMassExact
open FourGluonSeed DipoleWordBounds DepolarizationMixing

def pairColor (a b c d : ColorIndex) : ZRoot3 :=
  ZRoot3.add (sum8 (fun e => ZRoot3.mul (G a c e) (G b d e)))
    (sum8 (fun e => ZRoot3.mul (G a d e) (G b c e)))

def rowEnergy (a : ColorIndex) : ZRoot3 :=
  sum8 fun b => sum8 fun c => sum8 fun d => ZRoot3.mul (pairColor a b c d) (pairColor a b c d)

theorem row_energy : ∀ a : ColorIndex, rowEnergy a=(432,0) := by
  decide +kernel

def coefficient (h : Polarizations) : ℤ :=
  match (h 0).val,(h 1).val,(h 2).val,(h 3).val with
  | 0,0,0,0 => -3
  | 0,0,1,1 => -1
  | 0,1,0,1 => 2
  | 0,1,1,0 => -2
  | 1,0,0,1 => -2
  | 1,0,1,0 => 2
  | 1,1,0,0 => -1
  | 1,1,1,1 => -3
  | _,_,_,_ => 0

theorem coefficient_energy : (∑ h : Polarizations, (coefficient h)^2) = 36 := by
  decide +kernel

def kinS (ε : Fin 4 → R4) : ℝ :=
  dot (pairCurrent ε 0 1) (pairCurrent ε 2 3)/denominator 0 1+
    (dot (ε 0) (ε 2)*dot (ε 1) (ε 3)-dot (ε 0) (ε 3)*dot (ε 1) (ε 2))
def kinT (ε : Fin 4 → R4) : ℝ :=
  dot (pairCurrent ε 0 2) (pairCurrent ε 1 3)/denominator 0 2+
    (dot (ε 0) (ε 1)*dot (ε 2) (ε 3)-dot (ε 0) (ε 3)*dot (ε 1) (ε 2))
def kinU (ε : Fin 4 → R4) : ℝ :=
  dot (pairCurrent ε 0 3) (pairCurrent ε 1 2)/denominator 0 3+
    (dot (ε 0) (ε 1)*dot (ε 2) (ε 3)-dot (ε 0) (ε 2)*dot (ε 1) (ε 3))

theorem stripped_linear (ε : Fin 4 → R4) (c : StateConfiguration 4) :
    strippedAmplitude ε c=colorFactor c 0 1 2 3*kinS ε+
      colorFactor c 0 2 1 3*kinT ε+colorFactor c 0 3 1 2*kinU ε := by
  unfold strippedAmplitude exchange contact kinS kinT kinU
  ring

set_option maxHeartbeats 2000000 in
theorem kinematics (h : Polarizations) :
    kinS (fun i => polarization i (h i))=0 ∧
    kinT (fun i => polarization i (h i))=(coefficient h : ℝ) ∧
    kinU (fun i => polarization i (h i))=(coefficient h : ℝ) := by
  generalize h0 : h 0 = a
  generalize h1 : h 1 = b
  generalize h2 : h 2 = d
  generalize h3 : h 3 = e
  have hh : h = ![a,b,d,e] := by
    funext i
    fin_cases i <;> simp [h0,h1,h2,h3,Matrix.cons_val_two,Matrix.cons_val_three]
  rw [hh]
  fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;>
    norm_num [kinS,kinT,kinU,pairCurrent,cubicCurrent,denominator,
      dot,momentum,polarization,coefficient,Matrix.cons_val_two,Matrix.cons_val_three,
      show (2 : Fin 4) ≠ 0 by decide,show (2 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 0 by decide,show (3 : Fin 4) ≠ 1 by decide]

theorem stripped_eq (h : Polarizations) (c : StateConfiguration 4) :
    strippedAmplitude (fun i => polarization i (h i)) c=
      (coefficient h : ℝ)*(colorFactor c 0 2 1 3+colorFactor c 0 3 1 2) := by
  rw [stripped_linear,(kinematics h).1,(kinematics h).2.1,(kinematics h).2.2]
  ring

def tupleEquiv : (ColorIndex × ColorIndex × ColorIndex × ColorIndex) ≃ StateConfiguration 4 where
  toFun x := ![x.1,x.2.1,x.2.2.1,x.2.2.2]
  invFun c := (c 0,c 1,c 2,c 3)
  left_inv x := by rcases x with ⟨a,b,c,d⟩; rfl
  right_inv c := by funext i; fin_cases i <;> rfl

theorem sum_config (f : ColorIndex → ColorIndex → ColorIndex → ColorIndex → ℝ) :
    (∑ c : StateConfiguration 4, f (c 0) (c 1) (c 2) (c 3))=
      ∑ a : ColorIndex, ∑ b : ColorIndex, ∑ c : ColorIndex, ∑ d : ColorIndex, f a b c d := by
  rw [← Equiv.sum_comp tupleEquiv]
  change (∑ x : ColorIndex × ColorIndex × ColorIndex × ColorIndex,
    f x.1 x.2.1 x.2.2.1 x.2.2.2)=_
  simp only [Fintype.sum_prod_type]

theorem pair_interpret (c : StateConfiguration 4) :
    interpret (pairColor (c 0) (c 1) (c 2) (c 3))=
      4*(colorFactor c 0 2 1 3+colorFactor c 0 3 1 2) := by
  simp only [pairColor,interpret_add,interpret_sum8_finset,interpret_mul,colorFactor,
    structureConstant,div_mul_div_comm,← Finset.sum_div]
  ring

theorem pair_energy :
    (∑ c : StateConfiguration 4, (interpret (pairColor (c 0) (c 1) (c 2) (c 3)))^2)=3456 := by
  rw [sum_config (fun a b c d => (interpret (pairColor a b c d))^2)]
  have hr (a : ColorIndex) := congrArg interpret (row_energy a)
  simp only [rowEnergy,interpret_sum8_finset,interpret_mul,← pow_two] at hr
  have he : interpret (432,0)=(432 : ℝ) := by norm_num [interpret]
  rw [he] at hr
  simp only [hr]
  norm_num

theorem color_energy :
    (∑ c : StateConfiguration 4, (colorFactor c 0 2 1 3+colorFactor c 0 3 1 2)^2)=216 := by
  have hh := pair_energy
  simp_rw [pair_interpret,mul_pow] at hh
  rw [← Finset.mul_sum] at hh
  norm_num at hh
  linarith

theorem feynman_norm (h : Polarizations) (c : StateConfiguration 4) :
    Complex.normSq (feynmanAmplitude (fun i => polarization i (h i)) c)=
      (coefficient h : ℝ)^2*(colorFactor c 0 2 1 3+colorFactor c 0 3 1 2)^2 := by
  rw [feynmanAmplitude_eq,Complex.normSq_mul,Complex.normSq_neg,Complex.normSq_I,one_mul]
  simp only [Complex.normSq_ofReal,stripped_eq]
  ring

theorem mass_eq : mass=7776 := by
  rw [SeedMassBound.mass_eq_sum]
  simp_rw [feynman_norm]
  have hc : (∑ h : Polarizations, (coefficient h : ℝ)^2)=36 := by exact_mod_cast coefficient_energy
  simp_rw [← Finset.sum_mul,hc]
  rw [← Finset.mul_sum,color_energy]
  norm_num

#print axioms mass_eq
#print axioms row_energy
#print axioms stripped_eq
end Color.SeedMassExact
