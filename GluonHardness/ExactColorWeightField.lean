import GluonHardness.PreparedRankCoefficients
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! Exact rational pairs for the fixed color and Lorentz coefficient tables.
The two entries denote a+b√3; no algebraic constant is evaluated numerically. -/
namespace Color.ExactColorWeightField
open FourGluonSeed TreeAmplitudeModel SeparableTreeVertices
abbrev Q3 := QuadraticAlgebra ℚ 3 0
noncomputable def realMap : Q3 →ₐ[ℚ] ℝ := QuadraticAlgebra.lift ⟨Real.sqrt 3,by
  norm_num [←sq,Real.sq_sqrt]⟩

theorem real_pair (z : Q3) : realMap z=(z.re:ℝ)+(z.im:ℝ)*Real.sqrt 3 := by
  simp [realMap,QuadraticAlgebra.lift_apply_apply,Rat.smul_def]

def color (a b c : ColorIndex) : Q3 :=
  ⟨(G a b c).1/2,(G a b c).2/2⟩

theorem color_real (a b c : ColorIndex) : realMap (color a b c)=structureConstant a b c := by
  rw [real_pair]; simp [color,structureConstant,interpret]; ring

def atom4 (i : Component) (b : ColorIndex) : Fin 4 → Q3 :=
  fun u => if i=(b,u) then 1 else 0

def basis4 (u : Fin 4) : Fin 4 → Q3 := fun k => if k=u then 1 else 0

@[simp] theorem atom_real (i : Component) (b : ColorIndex) (u : Fin 4) :
    realMap (atom4 i b u)=atom i b u := by simp [atom4,atom]

@[simp] theorem basis_real (i u : Fin 4) : realMap (basis4 i u)=PreparedRankCoefficients.unit i u := by
  simp [basis4,PreparedRankCoefficients.unit]

def dot4 (x y : Fin 4 → Q3) := x 0*y 0-x 1*y 1-x 2*y 2-x 3*y 3

@[simp] theorem dot_real (x y : Fin 4 → Q3) : realMap (dot4 x y)=dot (fun i => realMap (x i)) (fun i => realMap (y i)) := by
  simp [dot,dot4]

def three (p q B C : Fin 4 → Q3) (u : Fin 4) :=
  dot4 B C*(p u-q u) + dot4 B (q-(-(p+q)))*C u + dot4 C ((-(p+q))-p)*B u

theorem three_real (p q B C : Fin 4 → Q3) (u : Fin 4) :
    realMap (three p q B C u)=cubicCurrent (fun i => realMap (p i)) (fun i => realMap (q i))
      (fun i => -(realMap (p i)+realMap (q i))) (fun i => realMap (B i)) (fun i => realMap (C i)) u := by
  simp [three,cubicCurrent,dot4,dot]

def leftBasis (o i j : Component) (k : Fin 4) : Q3 :=
  ∑ b : ColorIndex,∑ c : ColorIndex,color b c o.1 * three (basis4 k) 0 (atom4 i b) (atom4 j c) o.2

theorem left_real (o i j : Component) (k : Fin 4) :
    realMap (leftBasis o i j k)=leftWeight o i j (PreparedRankCoefficients.unit k) := by
  simp [leftBasis,leftWeight,coord,joinTwo,cubicVertex,Finset.sum_apply,three_real,color_real,
    Pi.smul_apply,smul_eq_mul]
  rfl

def four (a b c d : ColorIndex) (B C D : Fin 4 → Q3) (u : Fin 4) : Q3 :=
  ∑ e : ColorIndex,
    (color a b e*color c d e*(C u*dot4 B D-D u*dot4 B C)+
    color a c e*color b d e*(B u*dot4 C D-D u*dot4 B C)+
    color a d e*color b c e*(B u*dot4 C D-C u*dot4 B D))

def contactBasis (o i j k : Component) : Q3 :=
  ∑ b : ColorIndex,∑ c : ColorIndex,∑ d : ColorIndex,four o.1 b c d (atom4 i b) (atom4 j c) (atom4 k d) o.2

theorem contact_real (o i j k : Component) : realMap (contactBasis o i j k)=SeparableTreeVertices.contact o i j k := by
  simp [contactBasis,four,SeparableTreeVertices.contact,coord,joinThree,quarticVertex,Finset.sum_apply,color_real]

end Color.ExactColorWeightField
