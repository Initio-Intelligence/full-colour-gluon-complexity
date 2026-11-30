import GluonHardness.ActualGridRecovery
import GluonHardness.EncodedQueryFamily

namespace SourceCountingReduction.ActualWordRecovery
open RationalInterpolationRuntime GaussianInterpolationRuntime GaussianRecoveryRuntime

abbrev Input := EncodedQueryFamily.Input × List (List Fraction)

def normalizationPower (x : EncodedQueryFamily.Input) : Nat := x.1.1.1+(4+x.1.1.1)*x.1.1.2

def prepare (x : Input) : ActualGridRecovery.Input :=
  let q := EncodedQueryFamily.prepare x.1
  ((q.1.1,(q.1.2,q.2.1)),x.2)

def dividePower (n : Nat) (y : Fraction) : Fraction :=
  (y.1,y.2*(List.replicate n (6 : Int)).prod)

def recover (x : Input) : Fraction :=
  dividePower (normalizationPower x.1) (ActualGridRecovery.recover (prepare x)).1

theorem dividePower_valid (n : Nat) (y : Fraction) (hy : y.2≠0) : (dividePower n y).2≠0 := by
  simp only [dividePower,List.prod_replicate]
  exact mul_ne_zero hy (pow_ne_zero _ (by norm_num))

theorem dividePower_value (n : Nat) (y : Fraction) :
    value (dividePower n y)=value y/(6 : Rat)^n := by
  simp only [value,dividePower,List.prod_replicate,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  ring

theorem recover_valid (x : Input) (h : Valid (ActualGridRecovery.recover (prepare x))) :
    (recover x).2≠0 := dividePower_valid _ _ h.1

theorem recover_value (x : Input) :
    (value (recover x) : Real)=
      (complexValue (ActualGridRecovery.recover (prepare x))/(6 : Complex)^normalizationPower x.1).re := by
  simp only [recover,dividePower_value]
  push_cast
  have hp (e : Nat) : (((6 : Real)^e : Real) : Complex)=(6 : Complex)^e := by simp
  rw [← hp,Complex.div_ofReal_re]
  simp [complexValue]

/-- Error transport through the exact real-fraction normalization. The hypothesis
    is explicit; this lemma does not assert the physical sample error bound. -/
theorem recover_error (x : Input) (target : Complex) (ε : Real)
    (h : ‖complexValue (ActualGridRecovery.recover (prepare x))-
      (6 : Complex)^normalizationPower x.1*target‖≤ε) :
    |(value (recover x) : Real)-target.re|≤ε := by
  rw [recover_value]
  have hC : 1≤‖(6 : Complex)^normalizationPower x.1‖ := by
    rw [norm_pow]
    exact one_le_pow₀ (by norm_num)
  have hne : (6 : Complex)^normalizationPower x.1≠0 := pow_ne_zero _ (by norm_num)
  have he : complexValue (ActualGridRecovery.recover (prepare x))/(6 : Complex)^normalizationPower x.1-target=
      (complexValue (ActualGridRecovery.recover (prepare x))-
        (6 : Complex)^normalizationPower x.1*target)/(6 : Complex)^normalizationPower x.1 := by
    field_simp
  calc
    _ ≤ ‖complexValue (ActualGridRecovery.recover (prepare x))/(6 : Complex)^normalizationPower x.1-target‖ :=
      Complex.abs_re_le_norm _
    _ = ‖complexValue (ActualGridRecovery.recover (prepare x))-
      (6 : Complex)^normalizationPower x.1*target‖/‖(6 : Complex)^normalizationPower x.1‖ := by rw [he,norm_div]
    _ ≤ ‖complexValue (ActualGridRecovery.recover (prepare x))-
      (6 : Complex)^normalizationPower x.1*target‖ := div_le_self (norm_nonneg _) hC
    _ ≤ ε := h

#print axioms recover_error

#print axioms dividePower_value
#print axioms recover_value
end SourceCountingReduction.ActualWordRecovery
