import GluonHardness.AdjointColor
import GluonHardness.ClosedColorGraph
import Mathlib.GroupTheory.Perm.Sign

noncomputable section
namespace ClosedColorGraph.CubicPortReordering
open Color AdjointColor
variable {v e : ℕ}

def orientation (p : Equiv.Perm (Fin 3)) : ℤ := if p 1=p 0+1 then 1 else -1

private theorem local_permutation (β : Fin 3 → ColorIndex) (a b c : Fin 3)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    interpret (G (β a) (β b) (β c)) =
      (if b=a+1 then (1:ℝ) else -1)*interpret (G (β 0) (β 1) (β 2)) := by
  have h := real_G_cyclic (β 0) (β 1) (β 2)
  have h' := real_G_cyclic (β 1) (β 2) (β 0)
  have h0 := real_G_swap_last (β 0) (β 1) (β 2)
  have h1 := real_G_swap_last (β 1) (β 2) (β 0)
  have h2 := real_G_swap_last (β 2) (β 0) (β 1)
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num at * <;> linarith

def reorder (G : CubicGraph v e) (p : Fin v → Equiv.Perm (Fin 3)) : CubicGraph v e :=
  ⟨(Equiv.prodCongrRight p).trans G.incidence⟩

theorem signed (G : CubicGraph v e) (p : Fin v → Equiv.Perm (Fin 3)) :
    fEvaluation (reorder G p)=(∏ i,(orientation (p i):ℝ))*fEvaluation G := by
  unfold fEvaluation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro χ _
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _
  let β := portColor G χ i
  change interpret (Color.G (β (p i 0)) (β (p i 1)) (β (p i 2)))/2=_
  rw [local_permutation β _ _ _ ((p i).injective.ne (by decide)) ((p i).injective.ne (by decide)) ((p i).injective.ne (by decide))]
  by_cases h : p i 1=p i 0+1 <;> simp [orientation,h,β,neg_div]

theorem square (G : CubicGraph v e) (p : Fin v → Equiv.Perm (Fin 3)) :
    fEvaluation (reorder G p)^2=fEvaluation G^2 := by
  rw [signed,mul_pow,←Finset.prod_pow]
  have h (i : Fin v) : (orientation (p i):ℝ)^2=1 := by
    unfold orientation; split <;> norm_num
  simp [h]

def orders : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1,Equiv.swap 0 1,Equiv.swap 0 2,Equiv.swap 1 2,
    Equiv.swap 0 1 * Equiv.swap 0 2,Equiv.swap 0 2 * Equiv.swap 0 1]

private theorem exhaustive : ∀ a b c : Fin 3,a≠b → a≠c → b≠c →
    ∃ i : Fin 6,orders i 0=a ∧ orders i 1=b ∧ orders i 2=c := by decide +kernel

theorem orientation_sign (p : Equiv.Perm (Fin 3)) : orientation p=(Equiv.Perm.sign p:ℤ) := by
  obtain ⟨i,ha,hb,hc⟩ := exhaustive (p 0) (p 1) (p 2)
    (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
  have he : orders i=p := by apply Equiv.ext; intro j; fin_cases j <;> assumption
  rw [←he]
  fin_cases i <;> norm_num [orders,orientation,Equiv.Perm.sign_swap',map_mul,Equiv.swap_apply_def] <;> decide

def labelPermutation (G : CubicGraph v e) (c : Fin e → Fin 3)
    (hc : ∀ i,Function.Injective (fun j : Fin 3 => c (G.incidence (i,j)).1)) (i : Fin v) :
    Equiv.Perm (Fin 3) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hc i))

theorem ordered_ports (G : CubicGraph v e) (c : Fin e → Fin 3)
    (hc : ∀ i,Function.Injective (fun j : Fin 3 => c (G.incidence (i,j)).1)) (i : Fin v) (j : Fin 3) :
    c ((reorder G (fun i => (labelPermutation G c hc i).symm)).incidence (i,j)).1=j :=
  (labelPermutation G c hc i).apply_symm_apply j

theorem label_sign (G : CubicGraph v e) (c : Fin e → Fin 3)
    (hc : ∀ i,Function.Injective (fun j : Fin 3 => c (G.incidence (i,j)).1)) :
    fEvaluation (reorder G (fun i => (labelPermutation G c hc i).symm))=
      (∏ i,((Equiv.Perm.sign (labelPermutation G c hc i).symm : ℤ):ℝ))*fEvaluation G := by
  simp only [signed,orientation_sign]

end ClosedColorGraph.CubicPortReordering
