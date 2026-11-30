import GluonHardness.PhysicalColorWordExpansion
import GluonHardness.TreeComplexAmplitude

noncomputable section
namespace Color.PhysicalSeparatedVertices
open FourGluonSeed TreeComplexAmplitude TreeAmplitudeModel PhysicalColorLieWords
open scoped Matrix

def pureCurrent (x : Ket) (B : C4) : CCurrent := fun a => x a • B

theorem dot_scale (x y : ℂ) (B C : C4) : cdot (x • B) (y • C)=(x*y)*cdot B C := by
  simp only [cdot,Pi.smul_apply,smul_eq_mul]; ring

theorem cubic_scale (p q : R4) (x y : ℂ) (B C : C4) : cubic p q (x • B) (y • C)=(x*y) • cubic p q B C := by
  ext μ; simp only [cubic,cdot,Pi.smul_apply,smul_eq_mul]; ring

theorem two (p q : R4) (x y : Ket) (B C : C4) :
    join2 p q (pureCurrent x B) (pureCurrent y C)=pureCurrent (bracket x y) (cubic p q B C) := by
  ext a μ
  simp only [join2,vertexTwo,pureCurrent,cubic_scale,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    bracket_apply,Finset.sum_mul,f]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  ring

def first (B C D : C4) : C4 := fun μ => C μ*cdot B D-D μ*cdot B C
def second (B C D : C4) : C4 := fun μ => B μ*cdot C D-D μ*cdot B C
def third (B C D : C4) : C4 := fun μ => B μ*cdot C D-C μ*cdot B D

def kernel (a b c d : ColorIndex) : ℂ := ∑ e,f a b e*f c d e

theorem local_contact (a b c d : ColorIndex) (x y z : ℂ) (B C D : C4) (μ : Fin 4) :
    vertexThree a b c d (x • B) (y • C) (z • D) μ=
    (x*y*z*kernel a b c d)*first B C D μ+(x*y*z*kernel a c b d)*second B C D μ+
      (x*y*z*kernel a d b c)*third B C D μ := by
  simp only [vertexThree,kernel,first,second,third,dot_scale,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib,f,Complex.ofReal_mul]
  apply Finset.sum_congr rfl; intro e _; ring

theorem nested (x y z : Ket) (a : ColorIndex) :
    bracket x (bracket y z) a=∑ b,∑ c,∑ d,x b*y c*z d*kernel a b c d := by
  simp only [bracket_apply,Finset.sum_mul,Finset.mul_sum,kernel]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro d _
  apply Finset.sum_congr rfl; intro e _
  rw [cyclic b e a]; ring

theorem perm_second (x y z : Ket) (a : ColorIndex) :
    bracket y (bracket x z) a=∑ b,∑ c,∑ d,x b*y c*z d*kernel a c b d := by
  rw [nested,Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro d _; ring

theorem perm_third (x y z : Ket) (a : ColorIndex) :
    bracket z (bracket x y) a=∑ b,∑ c,∑ d,x b*y c*z d*kernel a d b c := by
  rw [nested,Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro d _; ring

theorem three (x y z : Ket) (B C D : C4) :
    join3 (pureCurrent x B) (pureCurrent y C) (pureCurrent z D)=
      pureCurrent (bracket x (bracket y z)) (first B C D)+pureCurrent (bracket y (bracket x z)) (second B C D)+
      pureCurrent (bracket z (bracket x y)) (third B C D) := by
  ext a μ
  simp only [join3,pureCurrent,Finset.sum_apply,local_contact,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_add_distrib]
  rw [nested x y z a,perm_second x y z a,perm_third x y z a]
  simp only [Finset.sum_mul]

theorem basis_leaf (i a : ColorIndex) (B : C4) : pureCurrent (basis i) B a=if a=i then B else 0 := by
  by_cases h : a=i <;> simp [pureCurrent,basis,h]

end Color.PhysicalSeparatedVertices
