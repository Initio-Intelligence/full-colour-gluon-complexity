import GluonHardness.RepeatedPairMoments

/-! Two permutations of the four open indices and exact change of basis on
the five concrete normalized projectors. -/
namespace Color.PairProjectorCrossing
open GadgetPowers RepeatedPairMoments

/-- False exchanges slots two and three, true exchanges slots two and four. -/
def permute {R : Type*} (pt : Bool) (A : Matrix PairIndex PairIndex R) :
    Matrix PairIndex PairIndex R := fun i j =>
  if pt then A (i.1,j.2) (j.1,i.2) else A (i.1,j.1) (i.2,j.2)

def coeff (pt : Bool) : Fin 5 → Fin 5 → ℤ := if pt then
  ![![15,-15,15,15,-15],
    ![-300,60,20,120,0],
    ![405,27,21,81,135],
    ![120,48,24,-36,-60],
    ![-120,0,40,-60,60]]
  else ![![15,15,15,15,15],
    ![300,60,-20,-120,0],
    ![405,-27,21,81,-135],
    ![120,-48,24,-36,60],
    ![120,0,-40,60,60]]

private def row (pt : Bool) (s : Fin 5) : Tensor4 :=
  tensorAdd (tensorScale (coeff pt s 0) Q0) (tensorAdd (tensorScale (coeff pt s 1) Q1)
    (tensorAdd (tensorScale (coeff pt s 2) Q2) (tensorAdd (tensorScale (coeff pt s 3) Q3)
      (tensorScale (coeff pt s 4) Q4))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem entries_false_0 : ∀ (a b c d : ColorIndex),
    ZRoot3.scale 120 (scaledProjector 0 a c b d) = row false 0 a b c d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem entries_false_1 : ∀ (a b c d : ColorIndex),
    ZRoot3.scale 120 (scaledProjector 1 a c b d) = row false 1 a b c d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem entries_false_2 : ∀ (a b c d : ColorIndex),
    ZRoot3.scale 120 (scaledProjector 2 a c b d) = row false 2 a b c d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem entries_false_3 : ∀ (a b c d : ColorIndex),
    ZRoot3.scale 120 (scaledProjector 3 a c b d) = row false 3 a b c d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem entries_false_4 : ∀ (a b c d : ColorIndex),
    ZRoot3.scale 120 (scaledProjector 4 a c b d) = row false 4 a b c d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem entries_true_0 : ∀ (a b c d : ColorIndex),
    ZRoot3.scale 120 (scaledProjector 0 a d c b) = row true 0 a b c d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem entries_true_1 : ∀ (a b c d : ColorIndex),
    ZRoot3.scale 120 (scaledProjector 1 a d c b) = row true 1 a b c d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem entries_true_2 : ∀ (a b c d : ColorIndex),
    ZRoot3.scale 120 (scaledProjector 2 a d c b) = row true 2 a b c d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem entries_true_3 : ∀ (a b c d : ColorIndex),
    ZRoot3.scale 120 (scaledProjector 3 a d c b) = row true 3 a b c d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem entries_true_4 : ∀ (a b c d : ColorIndex),
    ZRoot3.scale 120 (scaledProjector 4 a d c b) = row true 4 a b c d := by decide +kernel

private theorem entries : ∀ (pt : Bool) (s : Fin 5) (a b c d : ColorIndex),
    ZRoot3.scale 120 (if pt then scaledProjector s a d c b else scaledProjector s a c b d) =
      row pt s a b c d := by
  intro pt s
  cases pt <;> fin_cases s
  · exact entries_false_0
  · exact entries_false_1
  · exact entries_false_2
  · exact entries_false_3
  · exact entries_false_4
  · exact entries_true_0
  · exact entries_true_1
  · exact entries_true_2
  · exact entries_true_3
  · exact entries_true_4

noncomputable section
open scoped BigOperators Matrix

def permuteL (pt : Bool) : Pair →ₗ[ℂ] Pair where
  toFun := permute pt
  map_add' _ _ := by ext i j; cases pt <;> rfl
  map_smul' _ _ := by ext i j; cases pt <;> rfl

def mix (c : Fin 5 → ℂ) : Pair := ∑ j, c j • Q j

theorem row_eq (pt : Bool) (s : Fin 5) :
    permuteL pt (Q s) = mix (fun j => (coeff pt s j : ℂ)/120) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  have hh := congrArg (fun z => (interpret z : ℂ)) (entries pt s a b c d)
  simp only [row,tensorAdd,tensorScale,interpret_scale,interpret_add,
    Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_intCast,Complex.ofReal_ofNat,
    apply_ite interpret,apply_ite ((↑) : ℝ → ℂ)] at hh
  change permute pt (Q s) (a,b) (c,d) = _
  simp only [permute,mix,Fin.sum_univ_five,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,Q, RingHom.mapMatrix_apply,Matrix.map_apply,projectorMatrix,
    tensorMatrix,interpretTensor,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_ofNat]
  cases pt <;> dsimp [scaledProjector] at hh ⊢ <;> push_cast at * <;> linear_combination hh / 14400

theorem permute_mix (pt : Bool) (v : Fin 5 → ℂ) :
    permuteL pt (mix v) = mix (fun j => ∑ i, v i*((coeff pt i j : ℂ)/120)) := by
  simp only [mix,map_sum,map_smul,row_eq,Finset.smul_sum,smul_smul,Finset.sum_smul]
  rw [Finset.sum_comm]

theorem mix_mul (v w : Fin 5 → ℂ) :
    mix v * mix w = mix (fun j => v j*w j) := by
  simp only [mix, Finset.sum_mul, Matrix.smul_mul, Finset.mul_sum, Matrix.mul_smul,
    Q_mul, smul_ite,smul_zero,smul_smul]
  simp [mul_comm]

theorem mix_injective : Function.Injective mix := by
  intro v w h
  funext j
  have hh := congrArg (fun A : Pair => (Q j*A).trace) h
  simp only [mix,Finset.mul_sum,Matrix.mul_smul,Q_mul,smul_ite,smul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Matrix.trace_smul,Q_trace,smul_eq_mul] at hh
  exact (mul_left_inj' (show (projectorRank j : ℂ) ≠ 0 by fin_cases j <;> norm_num [projectorRank])).mp hh

#print axioms row_eq
end
end Color.PairProjectorCrossing
