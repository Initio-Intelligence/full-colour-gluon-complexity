import GluonHardness.MatrixUnitMHVEvaluator
import GluonHardness.CyclicSpinorPatch

/-! A common determinant-one shear supplies an affine patch for a finite
family of nonzero spinors. Its cyclic Parke–Taylor sum is computed directly
by the fixed matrix-unit evaluator. -/
noncomputable section
namespace MatrixUnitSpinorPatch
open Finset MatrixUnitMHVEvaluator MatrixUnitTraceCycle SpinorEikonal
variable {K : Type} [Field K] [DecidableEq K] {n q : ℕ}
abbrev Spin := Fin 2 → K
def shear (v : K) (u : Spin (K:=K)) : Spin (K:=K) := ![u 0+v*u 1,u 1]

theorem shear_bracket (v : K) (s t : Spin (K:=K)) : bracket (shear v s) (shear v t)=bracket s t := by
  simp [bracket,shear]; ring

theorem chart [Infinite K] (s : Fin n → Spin (K:=K)) (h : ∀ i,s i≠0) :
    ∃ (v : K) (t z : Fin n → K), (∀ i,t i≠0) ∧
      ∀ i,shear v (s i)=CyclicSpinorPatch.spinor t z i := by
  classical
  obtain ⟨v,hv⟩ := (univ.image (fun i => -(s i 0)/(s i 1))).exists_notMem
  let t := fun i => s i 0+v*s i 1
  have ht (i : Fin n) : t i≠0 := by
    intro hz
    change s i 0+v*s i 1=0 at hz
    by_cases h₁ : s i 1=0
    · apply h i; funext j; fin_cases j <;> simp_all
    · apply hv
      apply mem_image.mpr
      refine ⟨i,mem_univ _,?_⟩
      apply (div_eq_iff h₁).mpr
      linear_combination -hz
  refine ⟨v,t,fun i => s i 1/t i,ht,?_⟩
  intro i; funext j
  fin_cases j
  · rfl
  · change s i 1=t i*(s i 1/t i)
    field_simp [ht i]

def spinTrace (a b : Labels n q) (s : Fin n → Spin (K:=K)) (r h k : Fin n) : K := by
  classical
  exact ∑ p : Equiv.Perm (Fin n), if p.IsCycleOn Set.univ then
    (bracket (s h) (s k))^4 * (((p.toList r).map (unit (K:=K) a b)).prod).trace /
      (∏ i,bracket (s i) (s (p i))) else 0

theorem trace_value (a b : Labels n q) (s : Fin n → Spin (K:=K)) (r h k : Fin n)
    (v : K) (t z : Fin n → K) (hs : ∀ i,shear v (s i)=CyclicSpinorPatch.spinor t z i) :
    spinTrace a b s r h k = (bracket (s h) (s k))^4 / ((-1:K)^n*(∏ i,t i)^2) *
      traceSum a b z r := by
  classical
  have hb (i j) : bracket (s i) (s j) = -(t i*t j)*(z i-z j) := by
    rw [←shear_bracket v,hs,hs,CyclicSpinorPatch.bracket_patch]
  simp only [spinTrace,traceSum,mul_sum]
  apply sum_congr rfl
  intro p _
  split_ifs
  · have he : (∏ i,bracket (s i) (s (p i))) =
        (-1:K)^n*(∏ i,t i)^2*(∏ i,(z i-z (p i))) := by
      have turn (i : Fin n) : bracket (s i) (s (p i))=(-1:K)*(t i*t (p i))*(z i-z (p i)) := by rw [hb]; ring
      simp only [turn,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
        Equiv.prod_comp p t]
      ring
    rw [he]
    ring_nf
  · simp

theorem evaluate_mhv [CharZero K] [Nontrivial (Fin n)] (a b : Labels n q) (s : Fin n → Spin (K:=K))
    (hn : ∀ i,s i≠0) (hb : ∀ i j,i≠j → bracket (s i) (s j)≠0) (r h k : Fin n) :
    ∃ (t z : Fin n → K), (∀ i,t i≠0) ∧ Function.Injective z ∧
      spinTrace a b s r h k = (bracket (s h) (s k))^4 /
        ((-1:K)^n*(∏ i,t i)^2) * evaluate r a b z := by
  let : Infinite K := Infinite.of_injective (fun n : ℕ => (n:K)) Nat.cast_injective
  obtain ⟨v,t,z,ht,hs⟩ := chart s hn
  have hz : Function.Injective z := by
    intro i j he
    by_contra hij
    apply hb i j hij
    rw [←shear_bracket v,hs,hs,CyclicSpinorPatch.bracket_patch,he,sub_self,mul_zero]
  exact ⟨t,z,ht,hz,by rw [MatrixUnitMHVEvaluator.exact r a b z hz,trace_value a b s r h k v t z hs]⟩

end MatrixUnitSpinorPatch
