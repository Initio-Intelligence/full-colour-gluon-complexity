import GluonHardness.FixedCouplingBisection
import Mathlib.Basic.Real.Basic

/-! Exact interval invariants for the executed binary integer bisection. -/
namespace SourceCountingReduction.FixedCouplingBisection
open RationalInterpolationRuntime

noncomputable def lower (s : Fraction) : ℝ := (s.1 : ℝ)/(s.2 : ℝ)
noncomputable def upper (W : Int) (s : Fraction) : ℝ := ((s.1+W : Int) : ℝ)/(s.2 : ℝ)
def midpoint (W : Int) (s : Fraction) : Fraction := (2*s.1+W,2*s.2)

theorem midpoint_value (W : Int) (s : Fraction) :
    lower (midpoint W s)=(lower s+upper W s)/2 := by
  unfold lower upper midpoint
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem step_lower (test : Fraction → Bool) (W : Int) (s : Fraction) (hs : s.2≠0) :
    lower (step test W s)=if test (midpoint W s) then lower (midpoint W s) else lower s := by
  have hd : (s.2 : ℝ)≠0 := by exact_mod_cast hs
  by_cases ht : test (2*s.1+W,2*s.2)=true <;>
    simp only [step,midpoint,lower,ht,ite_true,ite_false] <;>
    push_cast <;> field_simp <;> ring

theorem step_upper (test : Fraction → Bool) (W : Int) (s : Fraction) (hs : s.2≠0) :
    upper W (step test W s)=if test (midpoint W s) then upper W s else lower (midpoint W s) := by
  have hd : (s.2 : ℝ)≠0 := by exact_mod_cast hs
  by_cases ht : test (2*s.1+W,2*s.2)=true <;>
    simp only [step,midpoint,upper,lower,ht,ite_true,ite_false] <;>
    push_cast <;> field_simp <;> ring

theorem run_bracket (test : Fraction → Bool) (W : Int) (initial : Fraction) (g : ℝ)
    (hD : 0 < initial.2) (hW : 0≤W) (hinit : lower initial≤g ∧ g≤upper W initial)
    (ht : ∀s : Fraction,0<s.2 → lower initial≤lower s → lower s≤upper W initial →
      (test s=true ↔ lower s≤g)) (k : Nat) :
    lower initial≤lower (run test W initial k) ∧ lower (run test W initial k)≤g ∧
      g≤upper W (run test W initial k) ∧ upper W (run test W initial k)≤upper W initial := by
  induction k with
  | zero => exact ⟨le_rfl,hinit.1,hinit.2,le_rfl⟩
  | succ k ih =>
    let s := run test W initial k
    have hds : 0<s.2 := by rw [show s.2=initial.2*2^k from run_denominator test W initial k]; positivity
    have hm : 0<(midpoint W s).2 := by dsimp [midpoint]; omega
    have hmid := midpoint_value W s
    have hlo : lower s≤lower (midpoint W s) := by dsimp only [s] at *; linarith
    have hhi : lower (midpoint W s)≤upper W s := by dsimp only [s] at *; linarith
    have he := ht (midpoint W s) hm (ih.1.trans hlo) (hhi.trans ih.2.2.2)
    rw [run_succ,step_lower test W s (ne_of_gt hds),step_upper test W s (ne_of_gt hds)]
    split_ifs with hb
    · exact ⟨ih.1.trans hlo,he.mp hb,ih.2.2.1,ih.2.2.2⟩
    · have hg : g≤lower (midpoint W s) := le_of_lt (lt_of_not_ge (fun h=>hb (he.mpr h)))
      exact ⟨ih.1,ih.2.1,hg,hhi.trans ih.2.2.2⟩

theorem run_error (test : Fraction → Bool) (W : Int) (initial : Fraction) (g : ℝ)
    (hD : 0 < initial.2) (hW : 0≤W) (hinit : lower initial≤g ∧ g≤upper W initial)
    (ht : ∀s : Fraction,0<s.2 → lower initial≤lower s → lower s≤upper W initial →
      (test s=true ↔ lower s≤g)) (k : Nat) :
    |lower (run test W initial k)-g|≤(W : ℝ)/(initial.2 : ℝ)*(1/2 : ℝ)^k := by
  have hh := run_bracket test W initial g hD hW hinit ht k
  rw [abs_of_nonpos (by linarith : lower (run test W initial k)-g≤0)]
  have hgap : upper W (run test W initial k)-lower (run test W initial k)=
      (W : ℝ)/(initial.2 : ℝ)*(1/2 : ℝ)^k := by
    unfold upper lower
    rw [Int.cast_add,run_denominator]
    push_cast
    have hd : (initial.2 : ℝ)≠0 := by exact_mod_cast ne_of_gt hD
    rw [div_pow,one_pow]
    field_simp
    ring
  linarith

#print axioms run_error
end SourceCountingReduction.FixedCouplingBisection
