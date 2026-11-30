import GluonHardness.ActualWordRecoverySemantics
import GluonHardness.EncodedQueryFamilySemantics
import GluonHardness.MixedWordOracleRecovery

namespace SourceCountingReduction.ActualWordRecoverySites
open ActualWordRecovery RationalInterpolationRuntime EncodedSeedScheduleCorrect
open Color Color.SeedSelectedSchedule Color.MixedWordOracleRecovery
set_option maxHeartbeats 2000000
attribute [local irreducible] EncodedQueryFamily.compile EncodedQueryRecovery.query ActualWordRecovery.recover

def parentZ (r mix : Nat) (w : List (Fin r × Fin r)) : ∀ n,Fin 4 ⊕ Fin n :=
  decodeParent (EncodedSeedSchedule.parentZ (r-4) mix (encodeWord w))
def parentW (r mix : Nat) (w : List (Fin r × Fin r)) : ∀ n,Fin 4 ⊕ Fin n :=
  decodeParent (EncodedSeedSchedule.parentW (r-4) mix (encodeWord w))

def input (r mix k p : Nat) (w : List (Fin r × Fin r))
    (answers : Fin (SeedRealCurrentRecovery.outerCount (emissionCount r mix w)) →
      Fin (SeedRealCurrentRecovery.innerCount (emissionCount r mix w)) → Fraction) : Input :=
  ((((r-4,mix),encodeWord w),(k,p)),List.ofFn (fun i => List.ofFn (answers i)))

theorem queries_eq (r : Nat) (hr : 4≤r) (mix k p : Nat) (w : List (Fin r × Fin r)) :
    EncodedQueryFamily.compile (((r-4,mix),encodeWord w),(k,p))=
      List.ofFn (fun i : Fin (SeedRealCurrentRecovery.outerCount (emissionCount r mix w)) =>
        List.ofFn (fun a : Fin (SeedRealCurrentRecovery.innerCount (emissionCount r mix w)) =>
          EncodedQueryRecovery.query (parentZ r mix w) (parentW r mix w) (emissionCount r mix w) k p i a)) := by
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le hr
  dsimp only [parentZ,parentW,emissionCount]
  rw [Nat.add_sub_cancel_left,decode_parentZ,decode_parentW]
  exact EncodedQueryFamilySemantics.compile_eq g mix k p w

theorem recover_valid (r : Nat) (hr : 4≤r) (mix k p : Nat) (w : List (Fin r × Fin r))
    (answers : Fin (SeedRealCurrentRecovery.outerCount (emissionCount r mix w)) →
      Fin (SeedRealCurrentRecovery.innerCount (emissionCount r mix w)) → Fraction)
    (hv : ∀ i a,(answers i a).2≠0) : (recover (input r mix k p w answers)).2≠0 := by
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le hr
  revert answers
  dsimp only [input,emissionCount]
  rw [Nat.add_sub_cancel_left]
  exact ActualWordRecoverySemantics.recover_valid g mix k p w

theorem oracle_error (r : Nat) (hr : 4≤r) (mix L k p : Nat) (w : List (Fin r × Fin r))
    (hk : L+SeedPhysicalRecovery.softGuard (emissionCount r mix w)≤k)
    (hp : L+SeedOracleRecovery.oracleGuard (emissionCount r mix w)≤p)
    (answers : Fin (SeedRealCurrentRecovery.outerCount (emissionCount r mix w)) →
      Fin (SeedRealCurrentRecovery.innerCount (emissionCount r mix w)) → Fraction)
    (hv : ∀ i a,(answers i a).2≠0)
    (ha : ∀ i a, |(value (answers i a) : Real)-EncodedQueryRecovery.value
      (parentZ r mix w) (parentW r mix w) (emissionCount r mix w) k p i a|≤
      (1/2 : Real)^p*EncodedQueryRecovery.value (parentZ r mix w) (parentW r mix w)
        (emissionCount r mix w) k p i a) :
    |(value (recover (input r mix k p w answers)) : Real)-mixedValue r hr mix w|≤(1/2 : Real)^L := by
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le hr
  have hk' : L+SeedPhysicalRecovery.softGuard (scheduleLength g mix w)≤k := by
    simpa only [emissionCount,scheduleLength,Nat.add_sub_cancel_left] using hk
  have hp' : L+SeedOracleRecovery.oracleGuard (scheduleLength g mix w)≤p := by
    simpa only [emissionCount,scheduleLength,Nat.add_sub_cancel_left] using hp
  revert answers
  dsimp only [input,parentZ,parentW,emissionCount,mixedValue]
  rw [Nat.add_sub_cancel_left,decode_parentZ,decode_parentW,seedAt_four_add]
  exact ActualWordRecoverySemantics.oracle_error g mix L k p w hk' hp'

#print axioms queries_eq
#print axioms recover_valid
#print axioms oracle_error
end SourceCountingReduction.ActualWordRecoverySites
