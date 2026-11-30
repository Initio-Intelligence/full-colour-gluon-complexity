import GluonHardness.RationalInterpolationRuntime
import Complexity.Computability.PolyTime.Int.Jet

/-! Executable coefficient extraction for the integer Lagrange numerators. -/
namespace SourceCountingReduction.IntegerCoefficientRuntime
open Turing.MultiTapeTM Polynomial
open SourceCountingReduction.RationalInterpolationRuntime
set_option maxHeartbeats 1000000

def linearFactor (_J : ℕ) (skip a : ℤ) : List ℤ := if a=skip then [1] else [-a,1]

def numeratorJet (J : ℕ) (skip : ℤ) (nodes : List ℤ) : List ℤ :=
  nodes.foldl (fun acc a => Cslib.mulZJet J acc (linearFactor J skip a)) (Cslib.truncZJet J [1])

abbrev jetInputEncoding := encPair (encPair encUnary encIntBin) (encList encIntBin)

@[fun_prop] theorem numeratorJet_polytime :
    ComputableInPolyTime (fun p : (ℕ × ℤ) × List ℤ => numeratorJet p.1.1 p.1.2 p.2)
      jetInputEncoding (encList encIntBin) := by
  apply Cslib.IntJet.computableInPolyTime_foldl_mulZJet encIntBin linearFactor
    (by fun_prop) (by fun_prop) (by fun_prop)
  · unfold linearFactor
    fun_prop
  · exact (PolyBounded.self).add (.const 2)
  · intro p a ha
    change _ ≤ (encPair (encPair encUnary encIntBin) (encList encIntBin) p).length+2
    have hmem := length_le_encList_of_mem encIntBin ha
    have hp := length_le_encPair_right (encPair encUnary encIntBin) (encList encIntBin) p
    have hb := Nat.size_add_le_max a.natAbs 1
    simp only [length_encIntBin] at hmem
    unfold linearFactor
    split_ifs
    · simp only [Polynomial.coeffNorm1_ofCoeffList,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,Int.natAbs_one,Nat.add_zero]
      simp
    · simp only [Polynomial.coeffNorm1_ofCoeffList,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,Int.natAbs_neg,Int.natAbs_one,Nat.add_zero]
      norm_num at hb
      omega

noncomputable def numeratorPoly (skip : ℤ) (nodes : List ℤ) : ℤ[X] :=
  (nodes.map (fun a => if a=skip then 1 else X-C a)).prod

theorem numeratorJet_coefficient (J k : ℕ) (skip : ℤ) (nodes : List ℤ) (hk : k<J) :
    (numeratorJet J skip nodes).getD k 0=(numeratorPoly skip nodes).coeff k := by
  have hh := Cslib.IntJet.X_pow_dvd_foldl_mulZJet J nodes (linearFactor J skip)
    (fun a => if a=skip then 1 else X-C a)
    (by
      intro a _
      unfold linearFactor
      split_ifs <;> simp [Polynomial.ofCoeffList]
      ring_nf
      simp)
    (Cslib.truncZJet J [1]) 1 (by
      simpa using Cslib.IntJet.X_pow_dvd_truncZJet_singleton J 1)
  have he := Polynomial.X_pow_dvd_iff.mp hh k hk
  simpa only [Polynomial.coeff_sub,Polynomial.coeff_ofCoeffList,one_mul,sub_eq_zero,
    numeratorJet,numeratorPoly] using he

def coefficientTerm (k : ℕ) (samples : List Sample) (s : Sample) : Fraction :=
  (s.2.1*(numeratorJet (k+1) s.1 (samples.map Prod.fst)).getD k 0,
    (lagrangeTerm 0 samples s).2)

def coefficient (k : ℕ) (samples : List Sample) : Fraction :=
  sumFractions (samples.map (coefficientTerm k samples))

abbrev coefficientInputEncoding := encPair encUnary (encList sampleEncoding)

@[fun_prop] theorem coefficientTerm_polytime :
    ComputableInPolyTime (fun p : (ℕ × List Sample) × Sample => coefficientTerm p.1.1 p.1.2 p.2)
      (encPair coefficientInputEncoding sampleEncoding) fractionEncoding := by
  let enc := encPair coefficientInputEncoding sampleEncoding
  have hjp : ComputableInPolyTime
      (fun p : (ℕ × List Sample) × Sample => ((p.1.1+1,p.2.1),p.1.2.map Prod.fst))
      enc jetInputEncoding := by fun_prop
  have hj := numeratorJet_polytime.comp hjp
  have hi : ComputableInPolyTime (fun p : (ℕ × List Sample) × Sample => p.1.1) enc encUnary := by fun_prop
  have hn := ComputableInPolyTime.intBin_mul'
    (by fun_prop : ComputableInPolyTime (fun p : (ℕ × List Sample) × Sample => p.2.2.1) enc encIntBin)
    (hj.listGetDWithInput hi 0)
  have hdp : ComputableInPolyTime
      (fun p : (ℕ × List Sample) × Sample => ((0,p.1.2),p.2))
      enc (encPair inputEncoding sampleEncoding) := by fun_prop
  exact hn.prod (lagrangeTerm_polytime.comp hdp).snd'

theorem coefficient_polytime :
    ComputableInPolyTime (fun p : ℕ × List Sample => coefficient p.1 p.2)
      coefficientInputEncoding fractionEncoding := by
  unfold coefficient
  fun_prop

noncomputable def interpolant (samples : List Sample) : ℚ[X] :=
  (samples.map (fun s => C ((s.2.1 : ℚ)/((lagrangeTerm 0 samples s).2 : ℚ)) *
    (numeratorPoly s.1 (samples.map Prod.fst)).map (Int.castRingHom ℚ))).sum

theorem coefficient_interpolant (k : ℕ) (samples : List Sample)
    (hd : ∀ s ∈ samples, s.2.2 ≠ 0) :
    value (coefficient k samples)=(interpolant samples).coeff k := by
  rw [coefficient,sumFractions_correct]
  · simp only [List.map_map,Function.comp_def,interpolant,Polynomial.coeff_list_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s _
    simp only [value,coefficientTerm,Int.cast_mul,Polynomial.lcoeff_apply,
      Polynomial.coeff_C_mul,Polynomial.coeff_map]
    rw [numeratorJet_coefficient (k+1) k s.1 (samples.map Prod.fst) (by omega)]
    change _ = ((s.2.1 : ℚ)/((lagrangeTerm 0 samples s).2 : ℚ))*
      ((numeratorPoly s.1 (samples.map Prod.fst)).coeff k : ℚ)
    ring
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact lagrangeTerm_den_ne_zero 0 samples s (hd s hs)

theorem numeratorPoly_eval (target skip : ℤ) (nodes : List ℤ) :
    ((numeratorPoly skip nodes).map (Int.castRingHom ℚ)).eval (target : ℚ)=
      ((nodes.map (fun a => if a=skip then 1 else target-a)).prod : ℚ) := by
  induction nodes with
  | nil => simp [numeratorPoly]
  | cons a nodes ih =>
    simp only [numeratorPoly,List.map_cons,List.prod_cons,Polynomial.map_mul,
      Polynomial.eval_mul,Int.cast_mul] at ih ⊢
    rw [ih]
    split_ifs <;> simp

theorem interpolant_eval (target : ℤ) (samples : List Sample)
    (hd : ∀ s ∈ samples, s.2.2 ≠ 0) :
    (interpolant samples).eval (target : ℚ)=value (interpolate target samples) := by
  rw [interpolate,sumFractions_correct]
  · simp only [interpolant,Polynomial.eval_listSum,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s _
    simp only [Polynomial.eval_mul,Polynomial.eval_C,numeratorPoly_eval,List.map_map,
      Function.comp_def,value,lagrangeTerm,Int.cast_mul]
    ring
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact lagrangeTerm_den_ne_zero target samples s (hd s hs)

theorem coefficient_correct (k : ℕ) (samples : List Sample)
    (hn : samples.Nodup) (hx : ∀ a ∈ samples, ∀ b ∈ samples, a.1=b.1 → a=b)
    (hd : ∀ s ∈ samples, s.2.2 ≠ 0)
    (P : ℚ[X]) (hdeg : P.degree < samples.length)
    (hv : ∀ s ∈ samples, P.eval (s.1 : ℚ)=value s.2) :
    value (coefficient k samples)=P.coeff k := by
  have he : interpolant samples=P := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Int.cast_injective : Function.Injective (fun x : ℤ => (x : ℚ)))).mono
    rintro x ⟨a,rfl⟩
    exact (interpolant_eval a samples hd).trans (interpolate_correct a samples hn hx hd P hdeg hv)
  rw [coefficient_interpolant k samples hd,he]

theorem coefficient_den_ne_zero (k : ℕ) (samples : List Sample)
    (hd : ∀ s ∈ samples, s.2.2 ≠ 0) : (coefficient k samples).2 ≠ 0 := by
  apply List.prod_ne_zero
  intro h
  obtain ⟨r,hr,he⟩ := List.mem_map.mp h
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  exact lagrangeTerm_den_ne_zero 0 samples s (hd s hs) he

#print axioms numeratorJet_polytime
#print axioms numeratorJet_coefficient
#print axioms coefficient_polytime
#print axioms coefficient_correct
#print axioms coefficient_den_ne_zero
end SourceCountingReduction.IntegerCoefficientRuntime
