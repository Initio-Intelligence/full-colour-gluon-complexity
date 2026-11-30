import GluonHardness.ActualClassedRecovery
import GluonHardness.EncodedColoringRounding

/-! Explicit signed rational weights, class transforms, prefactor, and comparison. -/
namespace SourceCountingReduction.ActualWeightedThreshold
open RationalInterpolationRuntime GaussianRecoveryRuntime ActualClassedRecovery
abbrev Parameters := (Fraction × Seven Int) × (Int × List Nat)
abbrev Input := Parameters × List Fraction

def signedPower (x : Fraction) (w : Int) : Fraction :=
  let p := powerFraction x w.natAbs
  if w<0 then (p.2,p.1) else p

def weights (x : Fraction) (w : Seven Int) : Seven Fraction :=
  (signedPower x w.1,signedPower x w.2.1,signedPower x w.2.2.1,signedPower x w.2.2.2.1,
    signedPower x w.2.2.2.2.1,signedPower x w.2.2.2.2.2.1,signedPower x w.2.2.2.2.2.2)

def transform (z : Fraction) : Fraction := (z.1+63*z.2,z.1-z.2)
def transformed (z : Seven Fraction) : Seven Fraction :=
  (transform z.1,transform z.2.1,transform z.2.2.1,transform z.2.2.2.1,
    transform z.2.2.2.2.1,transform z.2.2.2.2.2.1,transform z.2.2.2.2.2.2)

def weightList (z : Seven Fraction) : List Fraction :=
  [z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1,z.2.2.2.2.2.2]
def edgeFactor (z : Fraction) : Fraction := (z.1-z.2,64*z.2)
def productFractions (zs : List Fraction) : Fraction := ((zs.map Prod.fst).prod,(zs.map Prod.snd).prod)
def prefactor (z : Seven Fraction) (classes : List Nat) : Fraction :=
  productFractions (classes.map (fun c => edgeFactor ((weightList z).getD c (1,1))))

def partition (p : Parameters) (answers : List Fraction) : Fraction :=
  let z := weights p.1.1 p.1.2
  mulFraction (prefactor z p.2.2) (ActualClassedRecovery.recover ((p.2.2.length,transformed z),answers))

def lessEqual (a b : Fraction) : Bool :=
  let a' := EncodedColoringRounding.positiveDenominator a
  let b' := EncodedColoringRounding.positiveDenominator b
  decide (a'.1*b'.2≤b'.1*a'.2)

def decideThreshold (x : Input) : Bool :=
  lessEqual (signedPower x.1.1.1 x.1.2.1) (partition x.1 x.2)

theorem signedPower_value (x : Fraction) (w : Int) : value (signedPower x w)=value x^w := by
  cases w with
  | ofNat n => simp [signedPower,powerFraction_value,not_lt_of_ge (Int.natCast_nonneg n)]
  | negSucc n =>
    simp [signedPower,powerFraction,EncodedHistogramEnumeration.power,value,div_pow]

theorem signedPower_valid (x : Fraction) (w : Int) (hx : x.2≠0) (hn : x.1≠0) :
    (signedPower x w).2≠0 := by
  unfold signedPower
  split_ifs
  · simpa [powerFraction,EncodedHistogramEnumeration.power] using pow_ne_zero w.natAbs hn
  · exact powerFraction_valid x w.natAbs hx

theorem transform_valid (z : Fraction) (hz : z.2≠0) (hne : value z≠1) : (transform z).2≠0 := by
  intro h
  apply hne
  change z.1-z.2=0 at h
  simp [value,sub_eq_zero.mp h,hz]

theorem transform_value (z : Fraction) (hz : z.2≠0) :
    value (transform z)=(value z+63)/(value z-1) := by
  have hh : (z.2 : Rat)≠0 := by exact_mod_cast hz
  simp only [transform,value,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_sub]
  field_simp

theorem edgeFactor_valid (z : Fraction) (hz : z.2≠0) : (edgeFactor z).2≠0 :=
  mul_ne_zero (by decide) hz

theorem edgeFactor_value (z : Fraction) (hz : z.2≠0) : value (edgeFactor z)=(value z-1)/64 := by
  have hh : (z.2 : Rat)≠0 := by exact_mod_cast hz
  simp only [edgeFactor,value,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  field_simp

theorem productFractions_valid (zs : List Fraction) (hz : ∀ z∈zs,z.2≠0) :
    (productFractions zs).2≠0 := by
  apply List.prod_ne_zero
  intro h
  obtain ⟨z,hz',he⟩ := List.mem_map.mp h
  exact hz z hz' he

theorem productFractions_value (zs : List Fraction) : value (productFractions zs)=(zs.map value).prod := by
  induction zs with
  | nil => simp [productFractions,value]
  | cons z zs ih =>
    simp only [productFractions,List.map_cons,List.prod_cons,value,Int.cast_mul] at ih ⊢
    rw [mul_div_mul_comm,ih]

 theorem lessEqual_correct (a b : Fraction) (ha : a.2≠0) (hb : b.2≠0) :
    lessEqual a b=true ↔ value a≤value b := by
  have hA : (0 : Rat)<(EncodedColoringRounding.positiveDenominator a).2 := by
    exact_mod_cast EncodedColoringRounding.denominator_pos a ha
  have hB : (0 : Rat)<(EncodedColoringRounding.positiveDenominator b).2 := by
    exact_mod_cast EncodedColoringRounding.denominator_pos b hb
  simp only [lessEqual,decide_eq_true_eq,value]
  rw [←EncodedColoringRounding.fraction_eq a,←EncodedColoringRounding.fraction_eq b,
    div_le_div_iff₀ hA hB]
  constructor <;> intro h <;> exact_mod_cast h

#print axioms signedPower_value
#print axioms signedPower_valid
#print axioms transform_valid
#print axioms transform_value
#print axioms edgeFactor_value
#print axioms productFractions_value
#print axioms lessEqual_correct
end SourceCountingReduction.ActualWeightedThreshold
