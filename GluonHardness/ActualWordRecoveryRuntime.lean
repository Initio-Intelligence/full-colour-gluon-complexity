import GluonHardness.ActualWordRecovery
import GluonHardness.ActualGridRecoveryRuntime
import GluonHardness.QueryFamilyRuntime

namespace SourceCountingReduction.ActualWordRecoveryRuntime
open Turing.MultiTapeTM ActualWordRecovery RationalInterpolationRuntime
abbrev inputEncoding := encPair QueryFamilyRuntime.inputEncoding (encList (encList fractionEncoding))
set_option maxHeartbeats 1000000

@[fun_prop] theorem normalizationPower_polytime : ComputableInPolyTime normalizationPower
    QueryFamilyRuntime.inputEncoding encUnary := by
  unfold normalizationPower
  fun_prop

theorem prepare_polytime : ComputableInPolyTime prepare inputEncoding ActualGridRecoveryRuntime.inputEncoding := by
  unfold prepare
  have hq := QueryFamilyRuntime.prepare_polytime.comp (show ComputableInPolyTime
    (fun x : Input => x.1) inputEncoding QueryFamilyRuntime.inputEncoding by fun_prop)
  fun_prop

@[fun_prop] theorem dividePower_polytime : ComputableInPolyTime
    (fun p : Nat × Fraction => dividePower p.1 p.2)
    (encPair encUnary fractionEncoding) fractionEncoding := by
  unfold dividePower
  fun_prop

theorem recover_polytime : ComputableInPolyTime recover inputEncoding fractionEncoding := by
  have hg := ActualGridRecoveryRuntime.recover_polytime.comp prepare_polytime
  have he := normalizationPower_polytime.comp (show ComputableInPolyTime
    (fun x : Input => x.1) inputEncoding QueryFamilyRuntime.inputEncoding by fun_prop)
  apply (dividePower_polytime.comp (he.prod hg.fst')).of_enc_eq
  intro x
  rfl

#print axioms normalizationPower_polytime
#print axioms prepare_polytime
#print axioms dividePower_polytime
#print axioms recover_polytime
end SourceCountingReduction.ActualWordRecoveryRuntime
