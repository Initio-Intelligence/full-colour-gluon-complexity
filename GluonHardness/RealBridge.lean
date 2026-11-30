import GluonHardness.ColorCertificate
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Color

/-- The interpretation of the exact certificate arithmetic in the real numbers. -/
noncomputable def interpret (x : ZRoot3) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 3

theorem interpret_zero : interpret ZRoot3.zero = 0 := by
  norm_num [interpret, ZRoot3.zero]

theorem interpret_one : interpret ZRoot3.one = 1 := by
  norm_num [interpret, ZRoot3.one]

theorem interpret_add (x y : ZRoot3) :
    interpret (ZRoot3.add x y) = interpret x + interpret y := by
  simp only [interpret, ZRoot3.add, Int.cast_add]
  ring

theorem interpret_neg (x : ZRoot3) :
    interpret (ZRoot3.neg x) = - interpret x := by
  simp only [interpret, ZRoot3.neg, Int.cast_neg]
  ring

theorem interpret_scale (n : Int) (x : ZRoot3) :
    interpret (ZRoot3.scale n x) = (n : ℝ) * interpret x := by
  simp only [interpret, ZRoot3.scale, Int.cast_mul]
  ring

theorem interpret_mul (x y : ZRoot3) :
    interpret (ZRoot3.mul x y) = interpret x * interpret y := by
  rw [ZRoot3.mul_formula]
  simp only [interpret, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  have hs : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf
  simp only [hs]

theorem interpret_sum8 (f : ColorIndex → ZRoot3) :
    interpret (sum8 f) =
      interpret (f 0) + (interpret (f 1) + (interpret (f 2) +
      (interpret (f 3) + (interpret (f 4) + (interpret (f 5) +
      (interpret (f 6) + interpret (f 7))))))) := by
  simp only [sum8, interpret_add]

#print axioms interpret_mul

theorem interpret_sum8_finset (f : ColorIndex → ZRoot3) :
    interpret (sum8 f) = ∑ i : ColorIndex, interpret (f i) := by
  simp [sum8, interpret_add, Fin.sum_univ_succ]

abbrev RealTensor4 := ColorIndex → ColorIndex → ColorIndex → ColorIndex → ℝ

noncomputable def interpretTensor (A : Tensor4) : RealTensor4 :=
  fun a b c d => interpret (A a b c d)

noncomputable def realCompose (A B : RealTensor4) : RealTensor4 :=
  fun a b c d => ∑ e : ColorIndex, ∑ f : ColorIndex, A a b e f * B e f c d

theorem interpret_compose (A B : Tensor4) :
    interpretTensor (compose A B) =
      realCompose (interpretTensor A) (interpretTensor B) := by
  funext a b c d
  simp only [interpretTensor, compose, interpret_sum8_finset, interpret_mul, realCompose]

/-- A real-number tensor identity, obtained from the exact kernel certificate
by a proved interpretation preserving sums and products. -/
theorem real_six_vertex_gadget_identity (a b c d : ColorIndex) :
    realCompose (realCompose (interpretTensor X) (interpretTensor X))
      (interpretTensor X) a c b d =
    160 * interpretTensor identity a b c d +
      (16 * interpretTensor swap a b c d +
      (32 * interpretTensor cupCap a b c d +
      (30 * interpretTensor F a b c d + 2 * interpretTensor D2 a b c d))) := by
  rw [← interpret_compose, ← interpret_compose]
  change interpret (Y a b c d) = _
  rw [six_vertex_gadget_identity]
  simp [gadgetRHS, tensorAdd, tensorScale, interpret_add, interpret_scale, interpretTensor]

#print axioms interpret_compose
#print axioms real_six_vertex_gadget_identity
end Color
