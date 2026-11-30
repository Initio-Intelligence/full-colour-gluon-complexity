import GluonHardness.TreeAmplitudeModel
import GluonHardness.GraphBounds

/-! Explicit component bounds for the literal color and Lorentz tree vertices. -/
noncomputable section
namespace Color.TreeVertexBounds
open FourGluonSeed TreeAmplitudeModel
open scoped BigOperators

def VectorBound (X : R4) (A : ℝ) : Prop := ∀ μ, |X μ| ≤ A
def CurrentBound (X : Current) (A : ℝ) : Prop := ∀ a, VectorBound (X a) A

theorem structure_bound (a b c : ColorIndex) : |structureConstant a b c| ≤ 1 := by
  have h := abs_interpret_G_le_two a b c
  simp only [structureConstant,abs_div]
  norm_num
  linarith

theorem VectorBound.add {X Y : R4} {A B : ℝ} (hX : VectorBound X A) (hY : VectorBound Y B) :
    VectorBound (X+Y) (A+B) := fun μ => (abs_add_le _ _).trans (add_le_add (hX μ) (hY μ))

theorem VectorBound.sub {X Y : R4} {A B : ℝ} (hX : VectorBound X A) (hY : VectorBound Y B) :
    VectorBound (X-Y) (A+B) := by
  intro μ
  have h : |X μ-Y μ| ≤ |X μ|+|Y μ| := by simpa using abs_sub_le (X μ) 0 (Y μ)
  exact h.trans (add_le_add (hX μ) (hY μ))

theorem VectorBound.neg {X : R4} {A : ℝ} (hX : VectorBound X A) : VectorBound (-X) A := by
  intro μ
  simpa using hX μ

theorem dot_bound {X Y : R4} {A B : ℝ} (hA : 0 ≤ A)
    (hX : VectorBound X A) (hY : VectorBound Y B) : |dot X Y| ≤ 4*A*B := by
  have hm (μ) : |X μ*Y μ| ≤ A*B := by
    rw [abs_mul]
    exact mul_le_mul (hX μ) (hY μ) (abs_nonneg _) hA
  have h1 := abs_sub_le (X 0*Y 0) 0 (X 1*Y 1)
  have h2 := abs_sub_le (X 0*Y 0-X 1*Y 1) 0 (X 2*Y 2)
  have h3 := abs_sub_le (X 0*Y 0-X 1*Y 1-X 2*Y 2) 0 (X 3*Y 3)
  simp only [sub_zero,zero_sub,abs_neg] at h1 h2 h3
  dsimp only [dot]
  linarith [hm 0,hm 1,hm 2,hm 3]

theorem cubicCurrent_bound {p q B C : R4} {P A D : ℝ}
    (hP : 0 ≤ P) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hp : VectorBound p P) (hq : VectorBound q P)
    (hB : VectorBound B A) (hC : VectorBound C D) (μ : Fin 4) :
    |cubicCurrent p q (-(p+q)) B C μ| ≤ 32*P*A*D := by
  have hdiff := hp.sub hq
  have hqr := hq.sub (hp.add hq).neg
  have hrp := (hp.add hq).neg.sub hp
  have hb := dot_bound hA hB hC
  have hbc := dot_bound hA hB hqr
  have hcb := dot_bound hD hC hrp
  have h1 : |dot B C*(p μ-q μ)| ≤ (4*A*D)*(P+P) := by
    rw [abs_mul]
    exact mul_le_mul hb (hdiff μ) (abs_nonneg _) (by positivity)
  have h2 : |dot B (q-(-(p+q)))*C μ| ≤ (4*A*(P+(P+P)))*D := by
    rw [abs_mul]
    exact mul_le_mul hbc (hC μ) (abs_nonneg _) (by positivity)
  have h3 : |dot C ((-(p+q))-p)*B μ| ≤ (4*D*((P+P)+P))*A := by
    rw [abs_mul]
    exact mul_le_mul hcb (hB μ) (abs_nonneg _) (by positivity)
  have ht1 := abs_add_le (dot B C*(p μ-q μ)) (dot B (q-(-(p+q)))*C μ)
  have ht2 := abs_add_le (dot B C*(p μ-q μ)+dot B (q-(-(p+q)))*C μ)
    (dot C ((-(p+q))-p)*B μ)
  dsimp only [cubicCurrent]
  nlinarith

theorem cubicVertex_bound (a b c : ColorIndex) {p q B C : R4} {P A D : ℝ}
    (hP : 0 ≤ P) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hp : VectorBound p P) (hq : VectorBound q P)
    (hB : VectorBound B A) (hC : VectorBound C D) (μ : Fin 4) :
    |cubicVertex a b c p q B C μ| ≤ 32*P*A*D := by
  simp only [cubicVertex,Pi.smul_apply,smul_eq_mul,abs_mul]
  exact (mul_le_mul (structure_bound b c a)
    (cubicCurrent_bound hP hA hD hp hq hB hC μ) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem lorentz_difference_bound {X Y Z : R4} {A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hX : VectorBound X A) (hY : VectorBound Y B) (hZ : VectorBound Z C) (μ : Fin 4) :
    |Y μ*dot X Z-Z μ*dot X Y| ≤ 8*A*B*C := by
  have h1 : |Y μ*dot X Z| ≤ B*(4*A*C) := by
    rw [abs_mul]
    exact mul_le_mul (hY μ) (dot_bound hA hX hZ) (abs_nonneg _) hB
  have h2 : |Z μ*dot X Y| ≤ C*(4*A*B) := by
    rw [abs_mul]
    exact mul_le_mul (hZ μ) (dot_bound hA hX hY) (abs_nonneg _) hC
  have ht := abs_sub_le (Y μ*dot X Z) 0 (Z μ*dot X Y)
  simp only [sub_zero,zero_sub,abs_neg] at ht
  nlinarith

theorem structure_product (a b c d e f : ColorIndex) :
    |structureConstant a b c*structureConstant d e f| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul (structure_bound a b c) (structure_bound d e f) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem quarticVertex_bound (a b c d : ColorIndex) {X Y Z : R4} {A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hX : VectorBound X A) (hY : VectorBound Y B) (hZ : VectorBound Z C) (μ : Fin 4) :
    |quarticVertex a b c d X Y Z μ| ≤ 192*A*B*C := by
  have h1 := lorentz_difference_bound hA hB hC hX hY hZ μ
  have h2 : |X μ*dot Y Z-Z μ*dot X Y| ≤ 8*A*B*C := by
    have h := lorentz_difference_bound hB hA hC hY hX hZ μ
    rw [dot_comm Y X] at h
    nlinarith
  have h3 : |X μ*dot Y Z-Y μ*dot X Z| ≤ 8*A*B*C := by
    have h := lorentz_difference_bound hC hA hB hZ hX hY μ
    rw [dot_comm Z Y,dot_comm Z X] at h
    nlinarith
  have hmul (r : ℝ) (hr : |r| ≤ 1) (x : ℝ) (hx : |x| ≤ 8*A*B*C) :
      |r*x| ≤ 8*A*B*C := by
    rw [abs_mul]
    exact (mul_le_mul hr hx (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  unfold quarticVertex
  calc
    _ ≤ ∑ e : ColorIndex, |structureConstant a b e*structureConstant c d e*(Y μ*dot X Z-Z μ*dot X Y)+
      structureConstant a c e*structureConstant b d e*(X μ*dot Y Z-Z μ*dot X Y)+
      structureConstant a d e*structureConstant b c e*(X μ*dot Y Z-Y μ*dot X Z)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e : ColorIndex, 24*A*B*C := by
      apply Finset.sum_le_sum
      intro e _
      have hb1 := hmul _ (structure_product a b e c d e) _ h1
      have hb2 := hmul _ (structure_product a c e b d e) _ h2
      have hb3 := hmul _ (structure_product a d e b c e) _ h3
      exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add hb1 hb2)) hb3)).trans_eq (by ring)
    _ = _ := by simp [ColorIndex]; ring

theorem joinTwo_bound {p q : R4} {X Y : Current} {P A B : ℝ}
    (hP : 0 ≤ P) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : VectorBound p P) (hq : VectorBound q P)
    (hX : CurrentBound X A) (hY : CurrentBound Y B) :
    CurrentBound (joinTwo p q X Y) (2048*P*A*B) := by
  intro a μ
  simp only [joinTwo,Finset.sum_apply]
  calc
    _ ≤ ∑ b : ColorIndex, ∑ c : ColorIndex, |cubicVertex a b c p q (X b) (Y c) μ| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _b : ColorIndex, ∑ _c : ColorIndex, 32*P*A*B := by
      apply Finset.sum_le_sum
      intro b _
      exact Finset.sum_le_sum fun c _ => cubicVertex_bound a b c hP hA hB hp hq (hX b) (hY c) μ
    _ = _ := by simp [ColorIndex]; ring

theorem joinThree_bound {X Y Z : Current} {A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hX : CurrentBound X A) (hY : CurrentBound Y B) (hZ : CurrentBound Z C) :
    CurrentBound (joinThree X Y Z) (98304*A*B*C) := by
  intro a μ
  simp only [joinThree,Finset.sum_apply]
  calc
    _ ≤ ∑ b : ColorIndex, ∑ c : ColorIndex, ∑ d : ColorIndex, |quarticVertex a b c d (X b) (Y c) (Z d) μ| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro b _
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _b : ColorIndex, ∑ _c : ColorIndex, ∑ _d : ColorIndex, 192*A*B*C := by
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro c _
      exact Finset.sum_le_sum fun d _ => quarticVertex_bound a b c d hA hB hC (hX b) (hY c) (hZ d) μ
    _ = _ := by simp [ColorIndex]; ring

#print axioms structure_bound
#print axioms cubicVertex_bound
#print axioms quarticVertex_bound
#print axioms joinTwo_bound
#print axioms joinThree_bound
end Color.TreeVertexBounds
