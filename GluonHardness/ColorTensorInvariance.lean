import GluonHardness.ColorJacobi
import Mathlib.Basic.Complex.BigOperators

/-! Invariance of the actual contracted four-color tensor, derived from Jacobi. -/
noncomputable section
namespace Color.ColorTensorInvariance
open scoped BigOperators

def gC (a b c : ColorIndex) : ℂ := (interpret (G a b c) : ℂ)

theorem gC_antisymm (a b c : ColorIndex) : gC a b c = -gC a c b := by
  have h := AdjointColor.real_G_swap_last a c b
  unfold gC
  exact_mod_cast h

theorem gC_invariant (a i j k : ColorIndex) :
    (∑ b : ColorIndex, (gC a i b * gC b j k + gC a j b * gC i b k + gC a k b * gC i j b)) = 0 := by
  have hr := congrArg interpret (ColorJacobi.invariant_G a i j k)
  simp only [interpret_sum8_finset, interpret_add, interpret_mul, interpret_zero] at hr
  have hc := congrArg Complex.ofReal hr
  simpa only [Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_zero, gC, add_assoc] using hc

def pairG (i j k l : ColorIndex) : ℂ := ∑ c : ColorIndex, gC i j c * gC k l c

theorem gC_invariant_two (a i j c : ColorIndex) :
    (∑ b : ColorIndex, (gC a i b * gC b j c + gC a j b * gC i b c)) =
      -(∑ b : ColorIndex, gC a c b * gC i j b) := by
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [Finset.sum_add_distrib, add_assoc] using gC_invariant a i j c

/-- Contraction of two actual invariant G tensors is invariant on its four external colors. -/
theorem pairG_invariant (a i j k l : ColorIndex) :
    (∑ b : ColorIndex, (gC a i b * pairG b j k l + gC a j b * pairG i b k l +
      gC a k b * pairG i j b l + gC a l b * pairG i j k b)) = 0 := by
  have hs (c : ColorIndex) :
      (∑ b : ColorIndex, (gC a i b * (gC b j c * gC k l c) +
        gC a j b * (gC i b c * gC k l c) +
        gC a k b * (gC i j c * gC b l c) + gC a l b * (gC i j c * gC k b c))) =
      -(∑ b : ColorIndex, gC a c b * gC i j b * gC k l c) -
        (∑ b : ColorIndex, gC a c b * gC i j c * gC k l b) := by
    calc
      _ = (∑ b : ColorIndex, (gC a i b * gC b j c + gC a j b * gC i b c)) * gC k l c +
          gC i j c * (∑ b : ColorIndex, (gC a k b * gC b l c + gC a l b * gC k b c)) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro b hb
        ring
      _ = _ := by
        rw [gC_invariant_two, gC_invariant_two]
        simp only [neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum, sub_eq_add_neg]
        congr 1
        congr 1
        apply Finset.sum_congr rfl
        intro b hb
        ring
  have ht : (∑ c : ColorIndex, ∑ b : ColorIndex, gC a c b * gC i j c * gC k l b) =
      -(∑ c : ColorIndex, ∑ b : ColorIndex, gC a c b * gC i j b * gC k l c) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro c hc
    apply Finset.sum_congr rfl
    intro b hb
    rw [gC_antisymm a b c]
    ring
  unfold pairG
  simp only [Finset.mul_sum]
  simp_rw [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp_rw [hs]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ht]
  ring

#print axioms gC_invariant
#print axioms pairG_invariant
end Color.ColorTensorInvariance
