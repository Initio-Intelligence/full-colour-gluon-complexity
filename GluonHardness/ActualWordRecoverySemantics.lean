import GluonHardness.ActualWordRecoveryRuntime
import GluonHardness.ActualPhysicalRecovery
import GluonHardness.EncodedSeedScheduleCorrect

namespace SourceCountingReduction.ActualWordRecoverySemantics
open ActualWordRecovery RationalInterpolationRuntime GaussianInterpolationRuntime
open EncodedParentHierarchy EncodedSeedScheduleCorrect Color Color.SeedSelectedSchedule

/-- Complete raw answer rectangle for the literal compiled schedule. -/
def input (g mix k p : Nat) (w : List (Fin (4+g) × Fin (4+g)))
    (answers : Fin (SeedRealCurrentRecovery.outerCount (scheduleLength g mix w)) →
      Fin (SeedRealCurrentRecovery.innerCount (scheduleLength g mix w)) → Fraction) : Input :=
  ((((g,mix),encodeWord w),(k,p)),List.ofFn (fun i => List.ofFn (answers i)))

theorem prepare_input (g mix k p : Nat) (w : List (Fin (4+g) × Fin (4+g)))
    (answers : Fin (SeedRealCurrentRecovery.outerCount (scheduleLength g mix w)) →
      Fin (SeedRealCurrentRecovery.innerCount (scheduleLength g mix w)) → Fraction) :
    prepare (input g mix k p w answers)=
      (((parentList (scheduleParent g mix w false) (scheduleLength g mix w),
        parentList (scheduleParent g mix w true) (scheduleLength g mix w)),
        (scheduleLength g mix w,k)),List.ofFn (fun i => List.ofFn (answers i))) := by
  unfold prepare input EncodedQueryFamily.prepare
  rw [parentZ_correct,parentW_correct]
  simp only [encodeWord,List.length_map,scheduleLength]

theorem recover_valid (g mix k p : Nat) (w : List (Fin (4+g) × Fin (4+g)))
    (answers : Fin (SeedRealCurrentRecovery.outerCount (scheduleLength g mix w)) →
      Fin (SeedRealCurrentRecovery.innerCount (scheduleLength g mix w)) → Fraction)
    (hv : ∀ i a,(answers i a).2≠0) : (recover (input g mix k p w answers)).2≠0 := by
  apply ActualWordRecovery.recover_valid
  rw [prepare_input]
  exact ActualGridRecovery.recover_valid _ _ _ k answers hv

theorem recover_correct (g mix k p : Nat) (w : List (Fin (4+g) × Fin (4+g)))
    (answers : Fin (SeedRealCurrentRecovery.outerCount (scheduleLength g mix w)) →
      Fin (SeedRealCurrentRecovery.innerCount (scheduleLength g mix w)) → Fraction)
    (hv : ∀ i a,(answers i a).2≠0) :
    (value (recover (input g mix k p w answers)) : Real)=
      (EncodedQueryRecovery.recovered (scheduleParent g mix w false) (scheduleParent g mix w true)
        (scheduleLength g mix w) k (fun i a => (value (answers i a) : Real))/
        (6 : Complex)^(g+(4+g)*mix)).re := by
  rw [recover_value,prepare_input,ActualPhysicalRecovery.recovered_eq _ _ _ k answers hv]
  rfl

theorem oracle_error (g mix L k p : Nat) (w : List (Fin (4+g) × Fin (4+g)))
    (hk : L+SeedPhysicalRecovery.softGuard (scheduleLength g mix w)≤k)
    (hp : L+SeedOracleRecovery.oracleGuard (scheduleLength g mix w)≤p)
    (answers : Fin (SeedRealCurrentRecovery.outerCount (scheduleLength g mix w)) →
      Fin (SeedRealCurrentRecovery.innerCount (scheduleLength g mix w)) → Fraction)
    (hv : ∀ i a,(answers i a).2≠0)
    (ha : ∀ i a, |(value (answers i a) : Real)-EncodedQueryRecovery.value
      (scheduleParent g mix w false) (scheduleParent g mix w true) (scheduleLength g mix w) k p i a|≤
      (1/2 : Real)^p*EncodedQueryRecovery.value (scheduleParent g mix w false)
        (scheduleParent g mix w true) (scheduleLength g mix w) k p i a) :
    |(value (recover (input g mix k p w answers)) : Real)-
      (Matrix.trace ((LocalChannelPass.localPass (4+g))^[mix] (FourGluonSeed.grownSeed g)*
        DipoleWordBounds.wordObservable w)).re|≤(1/2 : Real)^L := by
  apply ActualWordRecovery.recover_error
  rw [prepare_input]
  have h := ActualPhysicalRecovery.oracle_error (scheduleParent g mix w false)
    (scheduleParent g mix w true) (scheduleLength g mix w) L k p hk hp answers hv ha
  rw [schedule_trace] at h
  exact h

#print axioms prepare_input
#print axioms recover_valid
#print axioms recover_correct
#print axioms oracle_error
end SourceCountingReduction.ActualWordRecoverySemantics
