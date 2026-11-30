import GluonHardness.TreeWard
import GluonHardness.DDMColorContraction

noncomputable section
namespace Color.PhysicalColorLieWords
open FourGluonSeed TreeAmplitudeModel ProjectedColorChain
open scoped Matrix
abbrev Ket := ColorIndex → ℂ
def f (a b c : ColorIndex) : ℂ := (structureConstant a b c : ℝ)
def basis (a : ColorIndex) : Ket := fun i => if i=a then 1 else 0
def rightGen (b : ColorIndex) : Matrix ColorIndex ColorIndex ℂ := fun i a => f i b a
def action (v : Ket) : Matrix ColorIndex ColorIndex ℂ := ∑ b,v b • rightGen b
def bracket (u v : Ket) : Ket := u ᵥ* action v

theorem cyclic (a b c : ColorIndex) : f a b c=f c a b := by unfold f; rw [f_cyclic]
theorem swap (a b c : ColorIndex) : f a b c= -f b a c := by unfold f; rw [f_swap,Complex.ofReal_neg]

theorem action_apply (v : Ket) (i a : ColorIndex) : action v i a=∑ b,v b*f i b a := by
  simp [action,rightGen,Matrix.sum_apply]

theorem bracket_apply (u v : Ket) (a : ColorIndex) : bracket u v a=∑ i,∑ j,u i*v j*f i j a := by
  simp only [bracket,Matrix.vecMul,dotProduct,action_apply,Finset.mul_sum,mul_assoc]

theorem basis_action (a : ColorIndex) : action (basis a)=rightGen a := by
  classical
  simp [action,basis,ite_smul]

theorem basis_bracket (a b : ColorIndex) : bracket (basis a) (basis b)=fun c => f a b c := by
  funext c; simp [bracket_apply,basis,ite_mul,mul_ite]

theorem comm_basis (a b : ColorIndex) :
    action (bracket (basis a) (basis b))=rightGen a*rightGen b-rightGen b*rightGen a := by
  ext i j
  rw [basis_bracket,action_apply]
  simp only [Matrix.sub_apply,Matrix.mul_apply,rightGen]
  have h := congrArg (fun t : ℝ => (t:ℂ)) (TreeWard.jacobi_pair i a b j)
  push_cast at h
  change (∑ e,(f i a e*f b j e-f i b e*f a j e+f i j e*f a b e))=0 at h
  have h₁ (e : ColorIndex) : f b j e=f e b j := cyclic b j e
  have h₂ (e : ColorIndex) : f a j e=f e a j := cyclic a j e
  have h₃ (e : ColorIndex) : f i j e= -f i e j := by rw [cyclic i j e,swap e i j]
  simp_rw [h₁,h₂,h₃] at h
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,neg_mul,Finset.sum_neg_distrib] at h
  rw [show (∑ e,f a b e*f i e j)=(∑ e,f i e j*f a b e) by apply Finset.sum_congr rfl; intro; intros; ring]
  linear_combination -h

theorem skew (u v : Ket) : bracket u v= -bracket v u := by
  funext a
  rw [bracket_apply,Pi.neg_apply,bracket_apply,Finset.sum_comm (f:=fun i j => v i*u j*f i j a)]
  simp only [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [swap j i a]; ring

theorem action_bracket (u v : Ket) : action (bracket u v)=action u*action v-action v*action u := by
  have left : action (bracket u v)=∑ i,∑ j,(u i*v j) • action (bracket (basis i) (basis j)) := by
    unfold action
    conv_lhs => simp only [bracket_apply,Finset.sum_smul,mul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [basis_bracket,Finset.smul_sum]
    simp only [mul_smul]
  rw [left]
  simp only [comm_basis,smul_sub,Finset.sum_sub_distrib]
  unfold action
  simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,Finset.smul_sum,smul_smul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [mul_comm]

theorem right_jacobi (x y z : Ket) :
    bracket x (bracket y z)=bracket (bracket x y) z-bracket (bracket x z) y := by
  change x ᵥ* action (bracket y z)=_
  rw [action_bracket,Matrix.vecMul_sub,←Matrix.vecMul_vecMul,←Matrix.vecMul_vecMul]; rfl

theorem generator_scale (b : ColorIndex) : generator b=(Complex.I*rootTwo) • rightGen b := by
  ext i j
  simp only [generator,Matrix.smul_apply,smul_eq_mul,AdjointColor.adjointMatrix_eq,rightGen,f,structureConstant]
  have h := f_swap b i j
  unfold structureConstant at h
  have he : interpret (G b i j) = -interpret (G i b j) := by linarith
  rw [he]; push_cast; ring

end Color.PhysicalColorLieWords
