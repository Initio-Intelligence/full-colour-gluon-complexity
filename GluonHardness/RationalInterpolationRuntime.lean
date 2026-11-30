import Complexity.Computability.PolyTime.Int.ExactDiv
import Complexity.Computability.Circuit.Rational.Runtime.Encode
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.LinearAlgebra.Lagrange

/-! An executable binary-integer Lagrange evaluator.  The output is an unreduced
fraction; no oracle, node selection, or graph compiler is assumed. -/
namespace SourceCountingReduction.RationalInterpolationRuntime
open Turing.MultiTapeTM
set_option maxHeartbeats 2000000

abbrev Fraction := ℤ × ℤ
abbrev Sample := ℤ × Fraction
abbrev fractionEncoding := encPair encIntBin encIntBin
abbrev sampleEncoding := encPair encIntBin fractionEncoding
abbrev inputEncoding := encPair encIntBin (encList sampleEncoding)

def value (r : Fraction) : ℚ := (r.1 : ℚ) / (r.2 : ℚ)

def commonDenominator (rs : List Fraction) : ℤ := (rs.map Prod.snd).prod

def sumFractions (rs : List Fraction) : Fraction :=
  let D := commonDenominator rs
  ((rs.map (fun r => r.1 * (D / r.2))).sum, D)

def lagrangeTerm (target : ℤ) (samples : List Sample) (s : Sample) : Fraction :=
  (s.2.1 * (samples.map (fun u => if u.1 = s.1 then 1 else target-u.1)).prod,
   s.2.2 * (samples.map (fun u => if u.1 = s.1 then 1 else s.1-u.1)).prod)

def interpolate (target : ℤ) (samples : List Sample) : Fraction :=
  sumFractions (samples.map (lagrangeTerm target samples))

@[fun_prop] theorem commonDenominator_polytime :
    ComputableInPolyTime commonDenominator (encList fractionEncoding) encIntBin := by
  unfold commonDenominator
  fun_prop

@[fun_prop] theorem sumFractions_polytime :
    ComputableInPolyTime sumFractions (encList fractionEncoding) fractionEncoding := by
  have hm : ComputableInPolyTime
      (fun rs : List Fraction => (rs.map (fun r => r.1 * (commonDenominator rs / r.2))))
      (encList fractionEncoding) (encList encIntBin) := by fun_prop
  have hn : ComputableInPolyTime
      (fun rs : List Fraction => (rs.map (fun r => r.1 * (commonDenominator rs / r.2))).sum)
      (encList fractionEncoding) encIntBin :=
    .of_tidy (ComputableTidilyInPolyTime.intBin_sum.comp hm.tidy)
  exact hn.prod commonDenominator_polytime

@[fun_prop] theorem lagrangeTerm_polytime :
    ComputableInPolyTime (fun p : (ℤ × List Sample) × Sample => lagrangeTerm p.1.1 p.1.2 p.2)
      (encPair inputEncoding sampleEncoding) fractionEncoding := by
  unfold lagrangeTerm
  fun_prop

theorem interpolate_polytime :
    ComputableInPolyTime (fun p : ℤ × List Sample => interpolate p.1 p.2)
      inputEncoding fractionEncoding := by
  unfold interpolate
  fun_prop

theorem interpolate_encoding_polytime :
    ComputableInPolyTime (fun p : ℤ × List Sample =>
      Cslib.Circuits.Rational.encodeRat (Rat.divInt (interpolate p.1 p.2).1 (interpolate p.1 p.2).2))
      inputEncoding encBits :=
  Cslib.Circuits.Rational.encodeDivInt_polytime.comp interpolate_polytime

theorem sumFractions_correct (rs : List Fraction) (hn : ∀ r ∈ rs, r.2 ≠ 0) :
    value (sumFractions rs) = (rs.map value).sum := by
  have hD : commonDenominator rs ≠ 0 := by
    unfold commonDenominator
    apply List.prod_ne_zero
    rintro h
    obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    exact hn r hr he
  have hDq : (commonDenominator rs : ℚ) ≠ 0 := by exact_mod_cast hD
  have hterm (r : Fraction) (hr : r ∈ rs) :
      ((r.1*(commonDenominator rs/r.2) : ℤ) : ℚ)/(commonDenominator rs : ℚ)=value r := by
    have hd : r.2 ∣ commonDenominator rs :=
      List.dvd_prod (List.mem_map.mpr ⟨r,hr,rfl⟩)
    have hrq : (r.2 : ℚ) ≠ 0 := by exact_mod_cast hn r hr
    have hc : ((commonDenominator rs / r.2 : ℤ) : ℚ) =
        (commonDenominator rs : ℚ) / (r.2 : ℚ) := by
      apply (eq_div_iff hrq).mpr
      exact_mod_cast Int.ediv_mul_cancel hd
    simp only [Int.cast_mul,hc,value]
    field_simp
  have hs (xs : List Fraction) (hxs : ∀ r ∈ xs, r ∈ rs) :
      (((xs.map (fun r => r.1*(commonDenominator rs/r.2))).sum : ℤ) : ℚ)/
        (commonDenominator rs : ℚ)=(xs.map value).sum := by
    induction xs with
    | nil => simp
    | cons r xs ih =>
      simp only [List.map_cons,List.sum_cons,Int.cast_add,add_div]
      rw [hterm r (hxs r (by simp)),ih (fun a ha => hxs a (by simp [ha]))]
  exact hs rs (fun _ h => h)

theorem prod_fraction {α : Type} (xs : List α) (f g : α → ℤ) :
    ((xs.map f).prod : ℚ)/((xs.map g).prod : ℚ)=
      (xs.map (fun a => (f a : ℚ)/(g a : ℚ))).prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.prod_cons,Int.cast_mul,mul_div_mul_comm,ih]

theorem lagrangeTerm_den_ne_zero (target : ℤ) (samples : List Sample) (s : Sample)
    (hs : s.2.2 ≠ 0) : (lagrangeTerm target samples s).2 ≠ 0 := by
  apply mul_ne_zero hs
  apply List.prod_ne_zero
  intro h
  obtain ⟨u,_,hu⟩ := List.mem_map.mp h
  split_ifs at hu with he
  · norm_num at hu
  · exact he (sub_eq_zero.mp hu).symm

theorem lagrangeTerm_value (target : ℤ) (samples : List Sample) (s : Sample) :
    value (lagrangeTerm target samples s)=value s.2 *
      (samples.map (fun u => if u.1=s.1 then (1 : ℚ)
        else ((target : ℚ)-(u.1 : ℚ))/((s.1 : ℚ)-(u.1 : ℚ)))).prod := by
  unfold value lagrangeTerm
  simp only [Int.cast_mul,mul_div_mul_comm,prod_fraction]
  congr 2
  apply List.map_congr_left
  intro u _
  split_ifs <;> simp

theorem interpolate_formula (target : ℤ) (samples : List Sample)
    (hden : ∀ s ∈ samples, s.2.2 ≠ 0) :
    value (interpolate target samples) =
      (samples.map (fun s => value s.2 *
        (samples.map (fun u => if u.1=s.1 then (1 : ℚ)
          else ((target : ℚ)-(u.1 : ℚ))/((s.1 : ℚ)-(u.1 : ℚ)))).prod)).sum := by
  rw [interpolate,sumFractions_correct]
  · simp only [List.map_map,Function.comp_def,lagrangeTerm_value]
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact lagrangeTerm_den_ne_zero target samples s (hden s hs)

set_option maxHeartbeats 200000 in
/-- Polynomial correctness for arbitrary distinct integer nodes and rational
    sample values, with the ordinary degree bound. -/
theorem interpolate_correct (target : ℤ) (samples : List Sample)
    (hn : samples.Nodup)
    (hx : ∀ a ∈ samples, ∀ b ∈ samples, a.1=b.1 → a=b)
    (hd : ∀ s ∈ samples, s.2.2 ≠ 0)
    (P : Polynomial ℚ) (hdeg : P.degree < samples.length)
    (hv : ∀ s ∈ samples, P.eval (s.1 : ℚ)=value s.2) :
    value (interpolate target samples)=P.eval (target : ℚ) := by
  let nodes : Sample → ℚ := fun s => s.1
  have hi : Set.InjOn nodes samples.toFinset := by
    intro a ha b hb hab
    apply hx a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb)
    change (a.1 : ℚ)=(b.1 : ℚ) at hab
    exact_mod_cast hab
  have hdg : P.degree < (samples.toFinset.card : WithBot ℕ) := by
    rw [List.toFinset_card_of_nodup hn]
    exact hdeg
  have hev : ∀ s ∈ samples.toFinset, P.eval (nodes s)=value s.2 :=
    fun s hs => hv s (List.mem_toFinset.mp hs)
  have hp : P=Lagrange.interpolate samples.toFinset nodes (fun s : Sample => value s.2) :=
    Lagrange.eq_interpolate_of_eval_eq (s := samples.toFinset) (v := nodes) (f := P)
      (fun s : Sample => value s.2) hi hdg hev
  have hb (s : Sample) (hs : s ∈ samples) :
      (Lagrange.basis samples.toFinset nodes s).eval (target : ℚ)=
        (samples.map (fun u => if u.1=s.1 then (1 : ℚ)
          else ((target : ℚ)-(u.1 : ℚ))/((s.1 : ℚ)-(u.1 : ℚ)))).prod := by
    rw [← List.prod_toFinset _ hn]
    unfold Lagrange.basis
    rw [Polynomial.eval_prod]
    rw [← Finset.prod_erase_mul _ _ (List.mem_toFinset.mpr hs)]
    simp only [ite_true,mul_one]
    apply Finset.prod_congr rfl
    intro u hu
    have hus := Finset.mem_erase.mp hu
    have hne : u.1 ≠ s.1 := by
      intro he
      exact hus.1 (hx u (List.mem_toFinset.mp hus.2) s hs he)
    simp only [Lagrange.basisDivisor,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_sub,Polynomial.eval_X,ite_eq_right hne,nodes]
    ring
  rw [interpolate_formula target samples hd,hp,Lagrange.interpolate_apply,
    Polynomial.eval_finsetSum]
  rw [← List.sum_toFinset _ hn]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Polynomial.eval_mul,Polynomial.eval_C,hb s (List.mem_toFinset.mp hs)]

theorem interpolate_den_ne_zero (target : ℤ) (samples : List Sample)
    (hd : ∀ s ∈ samples, s.2.2 ≠ 0) : (interpolate target samples).2 ≠ 0 := by
  apply List.prod_ne_zero
  intro h
  obtain ⟨r,hr,he⟩ := List.mem_map.mp h
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  exact lagrangeTerm_den_ne_zero target samples s (hd s hs) he

theorem interpolate_encoded_correct (target : ℤ) (samples : List Sample)
    (hn : samples.Nodup)
    (hx : ∀ a ∈ samples, ∀ b ∈ samples, a.1=b.1 → a=b)
    (hd : ∀ s ∈ samples, s.2.2 ≠ 0)
    (P : Polynomial ℚ) (hdeg : P.degree < samples.length)
    (hv : ∀ s ∈ samples, P.eval (s.1 : ℚ)=value s.2) :
    Cslib.Circuits.Rational.encodeRat
      (Rat.divInt (interpolate target samples).1 (interpolate target samples).2)=
      Cslib.Circuits.Rational.encodeRat (P.eval (target : ℚ)) := by
  congr 1
  rw [Rat.divInt_eq_div]
  exact interpolate_correct target samples hn hx hd P hdeg hv

#print axioms interpolate_polytime
#print axioms interpolate_encoding_polytime
#print axioms sumFractions_correct
#print axioms interpolate_formula
#print axioms interpolate_correct
#print axioms interpolate_den_ne_zero
#print axioms interpolate_encoded_correct
end SourceCountingReduction.RationalInterpolationRuntime
