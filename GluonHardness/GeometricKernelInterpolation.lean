import GluonHardness.GeometricLeadingCoefficient
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Lagrange

noncomputable section
namespace GeometricHamiltonian.Labels
open Finset Polynomial
variable {m : ℕ} (G : Labels m)

def xcoord (t : ℚ) (i : Fin m) : ℚ :=
  (1+t)*((G.left i).val+(G.right i).val+2:ℚ)/2
def ycoord (t : ℚ) (i : Fin m) : ℚ :=
  (1-t)*((G.left i).val-(G.right i).val:ℚ)/2
def point (t r : ℚ) (i : Fin m) := (G.xcoord t i,r*G.ycoord t i)
def q (t : ℚ) (e : Pair m) : ℚ[X] :=
  C ((G.xcoord t e.1-G.xcoord t e.2)^2) + C ((G.ycoord t e.1-G.ycoord t e.2)^2)*X
def denominator (t : ℚ) := ∏ e∈pairs m,G.q t e
def numerator (t : ℚ) := ∑ s∈cycles m,∏ e∈pairs m \ s,G.q t e

theorem q_neg_one (t : ℚ) (e : Pair m) : (G.q t e).eval (-1)=G.d t e := by
  simp [q,xcoord,ycoord,d,delta]; push_cast; ring

theorem q_square (t r : ℚ) (e : Pair m) :
    (G.q t e).eval (r^2)=squared (G.point t r) e := by
  simp [q,squared,point]; ring

theorem legal {t r : ℚ} (ht : 0<t) (htm : t*m≤1/2) (htq : t≤1/4) (hr : r≠0) :
    Function.Injective (G.point t r) := by
  intro i j hij
  by_contra hn
  let e := ordered i j
  have he : e∈pairs m := by rcases lt_or_gt_of_ne hn with h|h <;> simp [e,ordered,pairs,le_of_lt h,h]
  have hzero : G.point t r e.1=G.point t r e.2 := by
    rcases lt_or_gt_of_ne hn with h|h <;> simp [e,ordered,le_of_lt h,hij]
  have hx := congrArg Prod.fst hzero
  have hy := congrArg Prod.snd hzero
  change G.xcoord t e.1=G.xcoord t e.2 at hx
  change r*G.ycoord t e.1=r*G.ycoord t e.2 at hy
  have hd : G.d t e=0 := by rw [←G.q_neg_one]; simp [q,hx,mul_left_cancel₀ hr hy]
  have := G.abs_d_lower he ht htm htq
  rw [hd,abs_zero] at this; linarith

theorem polynomial_degree (hm : 3≤m) (t : ℚ) :
    (G.numerator t).natDegree ≤ m.choose 2-m := by
  apply natDegree_sum_le_of_forall_le
  intro s hs
  obtain ⟨hc,sub⟩ := cycle_edges hm hs
  calc
    _ ≤ _ := natDegree_prod_le _ _
    _ ≤ ∑ _e∈pairs m \ s,1 := by
      apply sum_le_sum; intro e _
      unfold q
      apply (natDegree_add_le ..).trans
      apply max_le (by simp)
      exact (natDegree_mul_le ..).trans (by simp)
    _ = _ := by simp [card_sdiff_of_subset sub,pair_count,hc]

theorem clears (hm : 3≤m) (t u : ℚ) (h : ∀ e∈pairs m,(G.q t e).eval u ≠ 0) :
    (G.numerator t).eval u=(G.denominator t).eval u*cycleSum (fun e => ((G.q t e).eval u)⁻¹) := by
  simp only [numerator,denominator,cycleSum,eval_finsetSum,eval_prod,mul_sum]
  apply sum_congr rfl
  intro s hs
  have sub := (cycle_edges hm hs).2
  have hn := prod_ne_zero_iff.mpr (fun e he => h e (sub he))
  rw [prod_inv_distrib,←prod_sdiff (f:=fun e => (G.q t e).eval u) sub]
  simp [mul_assoc,hn]

theorem at_negative (hm : 3≤m) {t : ℚ} (ht : 0<t) (htm : t*m≤1/2) (htq : t≤1/4) :
    G.continued t=(G.numerator t).eval (-1)/(G.denominator t).eval (-1) := by
  have hn (e) (he : e∈pairs m) : (G.q t e).eval (-1)≠0 := by
    rw [q_neg_one]; exact abs_pos.mp (ht.trans_le (G.abs_d_lower he ht htm htq))
  have hd : (G.denominator t).eval (-1) ≠ 0 := by
    rw [denominator,eval_prod]; exact prod_ne_zero_iff.mpr hn
  rw [G.clears hm t (-1) hn,mul_div_cancel_left₀ _ hd]
  simp only [continued,q_neg_one]

def node (i : ℕ) : ℚ := (i+1:ℚ)^2
theorem node_injective : Function.Injective node := by
  intro i j h; unfold node at h
  have h' : (i:ℚ) = j := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with v|v <;>
      linarith [Nat.cast_nonneg (α:=ℚ) i,Nat.cast_nonneg (α:=ℚ) j]
  exact_mod_cast h'

theorem interpolate (hm : 3≤m) {t : ℚ} (ht : 0<t) (htm : t*m≤1/2) (htq : t≤1/4) :
    G.continued t =
    (Lagrange.interpolate (range (m.choose 2+1)) node
      (fun i => (G.denominator t).eval (node i)*kernel (G.point t (i+1)))).eval (-1) /
      (G.denominator t).eval (-1) := by
  rw [G.at_negative hm ht htm htq]
  congr 2
  apply Lagrange.eq_interpolate_of_eval_eq _ node_injective.injOn
  · have hd : (G.numerator t).natDegree < (range (m.choose 2+1)).card := by
      rw [card_range]; have := G.polynomial_degree hm t; omega
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hd)
  · intro i _
    have hl := G.legal ht htm htq (show (i+1:ℚ)≠0 by positivity)
    have hw (e) (he : e∈pairs m) : (G.q t e).eval (node i)≠0 :=
      (G.q_square t (i+1) e).symm ▸ (squared_pos hl he).ne'
    simpa only [kernel,node,q_square] using G.clears hm t (node i) hw

end GeometricHamiltonian.Labels
