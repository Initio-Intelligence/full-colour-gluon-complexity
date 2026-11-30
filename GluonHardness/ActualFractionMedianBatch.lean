import GluonHardness.ActualFractionMedianAmplification
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Positivity

/-! A union bound may reuse the same uniform sample tuple across all fixed
queries. Independence between different queries is not required. -/
namespace SourceCountingReduction.ActualFractionMedianBatch
open RationalInterpolationRuntime Finset

 theorem error_bound {Q Ω : Type} [Fintype Q] [Fintype Ω] [DecidableEq Ω]
    (g : Q → Ω → Fraction) (hv : ∀q a,(g q a).2≠0) (μ t : Q → Real)
    (hgood : ∀q,2*Fintype.card Ω≤3*(univ.filter (fun a => |(value (g q a) : Real)-μ q|≤t q)).card)
    (r : Nat) :
    9^r * (univ.filter (fun ω : Fin (2*r) → Ω => ∃q,
      t q < |(value (ActualFractionMedian.median (List.ofFn (fun i => g q (ω i)))) : Real)-μ q|)).card ≤
      Fintype.card Q * (8^r * Fintype.card Ω^(2*r)) := by
  classical
  let B (q : Q) := univ.filter (fun ω : Fin (2*r) → Ω =>
      t q < |(value (ActualFractionMedian.median (List.ofFn (fun i => g q (ω i)))) : Real)-μ q|)
  have he : (univ.filter (fun ω : Fin (2*r) → Ω => ∃q,
      t q < |(value (ActualFractionMedian.median (List.ofFn (fun i => g q (ω i)))) : Real)-μ q|)) =
      univ.biUnion B := by ext ω; simp [B]
  rw [he]
  calc
    9^r * (univ.biUnion B).card ≤ 9^r * ∑q,(B q).card := by
      exact Nat.mul_le_mul_left _ (card_biUnion_le)
    _ = ∑q,9^r * (B q).card := by rw [mul_sum]
    _ ≤ ∑_q : Q,8^r * Fintype.card Ω^(2*r) := by
      apply sum_le_sum
      intro q hq
      exact ActualFractionMedianAmplification.error_bound (g q) (hv q) (μ q) (t q) (hgood q) r
    _ = Fintype.card Q * (8^r * Fintype.card Ω^(2*r)) := by simp

theorem amplification_budget (q : Nat) : 3*q*8^(24*(q+1))≤9^(24*(q+1)) := by
  have hb := one_add_mul_le_pow (a := (1/8 : Rat)) (by norm_num) (24*(q+1))
  have h : (3*q : Rat) ≤ (9/8 : Rat)^(24*(q+1)) := by
    norm_num at hb
    linarith
  rw [div_pow,le_div_iff₀ (by positivity)] at h
  exact_mod_cast h

theorem batch_one_third {Q Ω : Type} [Fintype Q] [Fintype Ω] [DecidableEq Ω]
    (g : Q → Ω → Fraction) (hv : ∀q a,(g q a).2≠0) (μ t : Q → Real)
    (hgood : ∀q,2*Fintype.card Ω≤3*(univ.filter (fun a => |(value (g q a) : Real)-μ q|≤t q)).card) :
    let r := 24*(Fintype.card Q+1)
    3*(univ.filter (fun ω : Fin (2*r) → Ω => ∃q,
      t q < |(value (ActualFractionMedian.median (List.ofFn (fun i => g q (ω i)))) : Real)-μ q|)).card ≤
      Fintype.card Ω^(2*r) := by
  classical
  dsimp only
  let r := 24*(Fintype.card Q+1)
  let B := (univ.filter (fun ω : Fin (2*r) → Ω => ∃q,
      t q < |(value (ActualFractionMedian.median (List.ofFn (fun i => g q (ω i)))) : Real)-μ q|)).card
  change 3*B≤Fintype.card Ω^(2*r)
  have he := error_bound g hv μ t hgood r
  have hb := amplification_budget (Fintype.card Q)
  have hh : 9^r*(3*B) ≤ 9^r*Fintype.card Ω^(2*r) := by
    calc
      9^r*(3*B) = 3*(9^r*B) := by ring
      _ ≤ 3*(Fintype.card Q*(8^r*Fintype.card Ω^(2*r))) := Nat.mul_le_mul_left 3 he
      _ = (3*Fintype.card Q*8^r)*Fintype.card Ω^(2*r) := by ring
      _ ≤ 9^r*Fintype.card Ω^(2*r) := Nat.mul_le_mul_right _ hb
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (9 : Nat)^r)).mp hh

#print axioms batch_one_third
#print axioms amplification_budget
#print axioms error_bound
end SourceCountingReduction.ActualFractionMedianBatch
