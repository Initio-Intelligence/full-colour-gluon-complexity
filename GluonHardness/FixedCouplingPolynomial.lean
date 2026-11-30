import GluonHardness.FixedCouplingBisectionSemantics

/-! Exact polynomial sign evaluation on unreduced binary rational inputs.
A finite polynomial is hardcoded data, never a real-number oracle. -/
namespace SourceCountingReduction.FixedCouplingPolynomial
open Turing.MultiTapeTM RationalInterpolationRuntime
set_option maxHeartbeats 1000000
abbrev Term := Nat×Fraction
abbrev termEncoding := encPair encUnary fractionEncoding

def multiply (a b : Fraction) : Fraction := (a.1*b.1,a.2*b.2)
def power (x : Fraction) (k : Nat) : Fraction := ((List.replicate k x.1).prod,(List.replicate k x.2).prod)
def term (x : Fraction) (t : Term) : Fraction := multiply t.2 (power x t.1)
def evaluate (ts : List Term) (x : Fraction) : Fraction := sumFractions (ts.map (term x))
def test (ts : List Term) (x : Fraction) : Bool := decide ((evaluate ts x).1≤0)

@[fun_prop] theorem multiply_polytime : ComputableInPolyTime (fun z : Fraction×Fraction=>multiply z.1 z.2)
    (encPair fractionEncoding fractionEncoding) fractionEncoding := by unfold multiply; fun_prop
@[fun_prop] theorem power_polytime : ComputableInPolyTime (fun z : Fraction×Nat=>power z.1 z.2)
    (encPair fractionEncoding encUnary) fractionEncoding := by unfold power; fun_prop
@[fun_prop] theorem term_polytime : ComputableInPolyTime (fun z : Fraction×Term=>term z.1 z.2)
    (encPair fractionEncoding termEncoding) fractionEncoding := by unfold term; fun_prop

theorem evaluate_polytime (ts : List Term) :
    ComputableInPolyTime (evaluate ts) fractionEncoding fractionEncoding := by
  have hm : ComputableInPolyTime (fun x : Fraction=>ts.map (term x)) fractionEncoding (encList fractionEncoding) := by
    apply ComputableInPolyTime.mapWithInput (encA := termEncoding)
    · exact .const ts
    · exact term_polytime
  exact sumFractions_polytime.comp hm

theorem test_polytime (ts : List Term) : ComputableInPolyTime (test ts) fractionEncoding encBool := by
  have he := evaluate_polytime ts
  have hn := (ComputableInPolyTime.fst encIntBin encIntBin).comp he
  have hz : ComputableInPolyTime (fun _ : Fraction=>(0 : Int)) fractionEncoding encIntBin := .const 0
  exact (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.intBin_le).comp (hn.pair hz)

noncomputable def polynomial (ts : List Term) : Polynomial ℚ :=
  (ts.map (fun t=>Polynomial.C (value t.2)*Polynomial.X^t.1)).sum

theorem multiply_value (a b : Fraction) : value (multiply a b)=value a*value b := by
  simp [multiply,value,div_mul_div_comm]
theorem power_value (x : Fraction) (k : Nat) : value (power x k)=(value x)^k := by
  simp [power,value,List.prod_replicate,div_pow]
theorem term_value (x : Fraction) (t : Term) : value (term x t)=value t.2*(value x)^t.1 := by
  rw [term,multiply_value,power_value]

theorem term_denominator_pos (x : Fraction) (t : Term) (hx : 0<x.2) (ht : 0<t.2.2) :
    0<(term x t).2 := by simp only [term,multiply,power,List.prod_replicate]; positivity

theorem evaluate_denominator_pos (ts : List Term) (x : Fraction)
    (hts : ∀t∈ts,0<t.2.2) (hx : 0<x.2) : 0<(evaluate ts x).2 := by
  unfold evaluate sumFractions commonDenominator
  apply List.prod_pos
  intro d hd
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  exact term_denominator_pos x t hx (hts t ht)

theorem evaluate_value (ts : List Term) (x : Fraction)
    (hts : ∀t∈ts,0<t.2.2) (hx : 0<x.2) : value (evaluate ts x)=(polynomial ts).eval (value x) := by
  rw [evaluate,sumFractions_correct]
  · change _ = (Polynomial.evalRingHom (value x)) (ts.map (fun t=>Polynomial.C (value t.2)*Polynomial.X^t.1)).sum
    rw [map_list_sum]
    simp only [List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    change value (term x t)=Polynomial.eval (value x) (Polynomial.C (value t.2)*Polynomial.X^t.1)
    simp [term_value]
  · intro a ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    exact ne_of_gt (term_denominator_pos x t hx (hts t ht))

noncomputable def terms (P : Polynomial ℚ) : List Term :=
  (List.range (P.natDegree+1)).map (fun i=>(i,((P.coeff i).num,((P.coeff i).den : Int))))

theorem terms_positive (P : Polynomial ℚ) : ∀t∈terms P,0<t.2.2 := by
  intro t ht
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  change (0 : Int)<((P.coeff i).den : Int)
  exact_mod_cast (P.coeff i).den_pos

theorem polynomial_terms (P : Polynomial ℚ) : polynomial (terms P)=P := by
  unfold polynomial terms
  simp only [List.map_map,Function.comp_def,value,Int.cast_natCast,Rat.num_div_den]
  rw [←List.sum_toFinset _ List.nodup_range]
  have hr : (List.range (P.natDegree+1)).toFinset=Finset.range (P.natDegree+1) := by ext i; simp
  rw [hr]
  exact P.as_sum_range_C_mul_X_pow.symm

theorem test_correct (ts : List Term) (x : Fraction)
    (hts : ∀t∈ts,0<t.2.2) (hx : 0<x.2) :
    test ts x=true ↔ (Polynomial.aeval (FixedCouplingBisection.lower x) (polynomial ts) : ℝ)≤0 := by
  have hd : (0 : ℝ)<((evaluate ts x).2 : ℝ) := by
    exact_mod_cast evaluate_denominator_pos ts x hts hx
  have hv : ((value (evaluate ts x) : ℚ) : ℝ)=
      Polynomial.aeval (FixedCouplingBisection.lower x) (polynomial ts) := by
    rw [evaluate_value ts x hts hx]
    have hh := (Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℝ) (value x) (polynomial ts)).symm
    change ((Polynomial.eval (value x) (polynomial ts) : ℚ) : ℝ)=
      Polynomial.aeval ((value x : ℚ) : ℝ) (polynomial ts) at hh
    simpa only [FixedCouplingBisection.lower,value,Rat.cast_div,Rat.cast_intCast] using hh
  rw [test,decide_eq_true_eq,←hv]
  simp only [value,Rat.cast_div,Rat.cast_intCast]
  rw [div_le_iff₀ hd]
  simp only [zero_mul]
  norm_cast

#print axioms test_polytime
#print axioms polynomial_terms
end SourceCountingReduction.FixedCouplingPolynomial
