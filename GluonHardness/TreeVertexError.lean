import GluonHardness.TreeVertexBounds

/-! Exact telescoping identities and componentwise error estimates for actual vertices. -/
noncomputable section
namespace Color.TreeVertexError
open FourGluonSeed TreeAmplitudeModel TreeVertexBounds

theorem cubic_difference (a b c : ColorIndex) (p q p' q' X Y X' Y' : R4) :
    cubicVertex a b c p q X Y-cubicVertex a b c p' q' X' Y' =
      cubicVertex a b c (p-p') (q-q') X Y+
      cubicVertex a b c p' q' (X-X') Y+cubicVertex a b c p' q' X' (Y-Y') := by
  ext μ
  simp only [cubicVertex,cubicCurrent,dot,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,
    Pi.smul_apply,smul_eq_mul]
  ring

theorem quartic_difference (a b c d : ColorIndex) (X Y Z X' Y' Z' : R4) :
    quarticVertex a b c d X Y Z-quarticVertex a b c d X' Y' Z' =
      quarticVertex a b c d (X-X') Y Z+
      quarticVertex a b c d X' (Y-Y') Z+quarticVertex a b c d X' Y' (Z-Z') := by
  ext μ
  simp only [quarticVertex,Pi.sub_apply,Pi.add_apply,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [dot,Pi.sub_apply]
  ring

theorem joinTwo_difference (p q p' q' : R4) (X Y X' Y' : Current) :
    joinTwo p q X Y-joinTwo p' q' X' Y' =
      joinTwo (p-p') (q-q') X Y+joinTwo p' q' (X-X') Y+joinTwo p' q' X' (Y-Y') := by
  ext a μ
  simp only [joinTwo,Pi.sub_apply,Pi.add_apply,Finset.sum_apply,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  exact congrFun (cubic_difference a b c p q p' q' (X b) (Y c) (X' b) (Y' c)) μ

theorem joinThree_difference (X Y Z X' Y' Z' : Current) :
    joinThree X Y Z-joinThree X' Y' Z' =
      joinThree (X-X') Y Z+joinThree X' (Y-Y') Z+joinThree X' Y' (Z-Z') := by
  ext a μ
  simp only [joinThree,Pi.sub_apply,Pi.add_apply,Finset.sum_apply,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  exact congrFun (quartic_difference a b c d (X b) (Y c) (Z d) (X' b) (Y' c) (Z' d)) μ

theorem current_add {X Y : Current} {A B : ℝ}
    (hX : CurrentBound X A) (hY : CurrentBound Y B) : CurrentBound (X+Y) (A+B) :=
  fun a => (hX a).add (hY a)

theorem joinTwo_error {p q p' q' : R4} {X Y X' Y' : Current} {P A B EP EA EB : ℝ}
    (hP : 0 ≤ P) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hEP : 0 ≤ EP) (hEA : 0 ≤ EA) (hEB : 0 ≤ EB)
    (hp' : VectorBound p' P) (hq' : VectorBound q' P)
    (hp : VectorBound (p-p') EP) (hq : VectorBound (q-q') EP)
    (hX : CurrentBound X A) (hX' : CurrentBound X' A) (hY : CurrentBound Y B)
    (hDX : CurrentBound (X-X') EA) (hDY : CurrentBound (Y-Y') EB) :
    CurrentBound (joinTwo p q X Y-joinTwo p' q' X' Y')
      (2048*(EP*A*B+P*EA*B+P*A*EB)) := by
  rw [joinTwo_difference]
  have h := current_add (current_add
    (joinTwo_bound hEP hA hB hp hq hX hY)
    (joinTwo_bound hP hEA hB hp' hq' hDX hY))
    (joinTwo_bound hP hA hEB hp' hq' hX' hDY)
  convert h using 1
  ring

theorem joinThree_error {X Y Z X' Y' Z' : Current} {A B C EA EB EC : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hEA : 0 ≤ EA) (hEB : 0 ≤ EB) (hEC : 0 ≤ EC)
    (hX' : CurrentBound X' A) (hY : CurrentBound Y B) (hY' : CurrentBound Y' B)
    (hZ : CurrentBound Z C) (hDX : CurrentBound (X-X') EA)
    (hDY : CurrentBound (Y-Y') EB) (hDZ : CurrentBound (Z-Z') EC) :
    CurrentBound (joinThree X Y Z-joinThree X' Y' Z')
      (98304*(EA*B*C+A*EB*C+A*B*EC)) := by
  rw [joinThree_difference]
  have h := current_add (current_add
    (joinThree_bound hEA hB hC hDX hY hZ)
    (joinThree_bound hA hEB hC hX' hDY hZ))
    (joinThree_bound hA hB hEC hX' hY' hDZ)
  convert h using 1
  ring

#print axioms joinTwo_difference
#print axioms joinThree_difference
#print axioms joinTwo_error
#print axioms joinThree_error
end Color.TreeVertexError
