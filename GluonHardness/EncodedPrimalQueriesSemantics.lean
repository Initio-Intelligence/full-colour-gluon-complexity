import GluonHardness.EncodedPrimalQueries
import GluonHardness.EncodedMedialTableSemantics
import GluonHardness.EncodedSeedScheduleCorrect
import GluonHardness.SeedOracleRecovery
import GluonHardness.SeedColorReduction
import GluonHardness.MixedWordOracleRecovery

noncomputable section
namespace Color.EncodedPrimalQueriesSemantics
open MedialNetwork EncodedMedialTableSemantics
set_option maxHeartbeats 1000000

theorem queryCount_eq (m : Nat) : EncodedPrimalQueries.queryCount m=GadgetSelection.queryCount m := by
  rw [EncodedPrimalQueries.queryCount,←List.length_map (EncodedHistogramEnumeration.histogram m)]
  exact EncodedHistogramEnumeration.enumerate_length m

theorem wordPrecision_eq (m : Nat) : EncodedPrimalQueries.wordPrecision m=ColorWordReduction.wordPrecision m := rfl
theorem totalGuard_eq (n : Nat) : EncodedPrimalQueries.totalGuard n=SeedRealCurrentRecovery.totalGuard n := rfl
theorem directionBits_eq (n : Nat) : EncodedPrimalQueries.directionBits n=SeedPhysicalRecovery.directionBits n := rfl

theorem softGuard_eq (n : Nat) : EncodedPrimalQueries.softGuard n=SeedPhysicalRecovery.softGuard n := by
  unfold SeedPhysicalRecovery.softGuard
  rw [MultiSoftAmplitudePrecision.precisionGuard_eq]
  rw [←totalGuard_eq,←directionBits_eq]
  simp [EncodedPrimalQueries.softGuard]

theorem oracleGuard_eq (n : Nat) : EncodedPrimalQueries.oracleGuard n=SeedOracleRecovery.oracleGuard n := by
  unfold SeedOracleRecovery.oracleGuard
  rw [MultiSoftOraclePrecision.normGuard_eq]
  rw [←totalGuard_eq,←directionBits_eq]
  simp [EncodedPrimalQueries.oracleGuard]

def actualWord {m : Nat} (σ : Equiv.Perm (Dart m)) (i : Nat) :
    List (Fin (EncodedPrimalQueries.sites m i) × Fin (EncodedPrimalQueries.sites m i)) :=
  EncodedColoredWordSemantics.queryWord (medialWiring σ) i

def actualMix {m : Nat} (σ : Equiv.Perm (Dart m)) (i : Nat) : Nat :=
  ColorWordReduction.wordPrecision m+
    Color.mixingGuard (EncodedPrimalQueries.sites m i) (actualWord σ i).length

def actualEmissions {m : Nat} (σ : Equiv.Perm (Dart m)) (i : Nat) : Nat :=
  MixedWordOracleRecovery.emissionCount (EncodedPrimalQueries.sites m i) (actualMix σ i) (actualWord σ i)

def actualEnergy {m : Nat} (σ : Equiv.Perm (Dart m)) (i : Nat) : Nat :=
  ColorWordReduction.wordPrecision m+SeedPhysicalRecovery.softGuard (actualEmissions σ i)
def actualPrecision {m : Nat} (σ : Equiv.Perm (Dart m)) (i : Nat) : Nat :=
  ColorWordReduction.wordPrecision m+SeedOracleRecovery.oracleGuard (actualEmissions σ i)

theorem word_eq {m : Nat} (σ : Equiv.Perm (Dart m)) (i : Nat) :
    EncodedPrimalQueries.word (m,rotationTable σ) i=EncodedSeedScheduleCorrect.encodeWord (actualWord σ i) :=
  compile_eq_queryWord σ i

theorem mix_eq {m : Nat} (σ : Equiv.Perm (Dart m)) (i : Nat) :
    EncodedPrimalQueries.mix (m,rotationTable σ) i=actualMix σ i := by
  unfold EncodedPrimalQueries.mix actualMix
  rw [wordPrecision_eq,word_eq]
  simp only [EncodedSeedScheduleCorrect.encodeWord,List.length_map]
  rfl

theorem emissions_eq {m : Nat} (σ : Equiv.Perm (Dart m)) (i : Nat) :
    EncodedPrimalQueries.emissions (m,rotationTable σ) i=actualEmissions σ i := by
  unfold EncodedPrimalQueries.emissions actualEmissions MixedWordOracleRecovery.emissionCount
  rw [mix_eq,word_eq]
  simp only [EncodedSeedScheduleCorrect.encodeWord,List.length_map]

theorem energy_eq {m : Nat} (σ : Equiv.Perm (Dart m)) (i : Nat) :
    EncodedPrimalQueries.energy (m,rotationTable σ) i=actualEnergy σ i := by
  simp only [EncodedPrimalQueries.energy,actualEnergy,wordPrecision_eq,softGuard_eq,emissions_eq]

theorem precision_eq {m : Nat} (σ : Equiv.Perm (Dart m)) (i : Nat) :
    EncodedPrimalQueries.precision (m,rotationTable σ) i=actualPrecision σ i := by
  simp only [EncodedPrimalQueries.precision,actualPrecision,wordPrecision_eq,oracleGuard_eq,emissions_eq]

theorem parameters_eq {m : Nat} (σ : Equiv.Perm (Dart m)) (i : Nat) :
    EncodedPrimalQueries.parameters (m,rotationTable σ) i=
      (((EncodedPrimalQueries.sites m i-4,actualMix σ i),EncodedSeedScheduleCorrect.encodeWord (actualWord σ i)),
        (actualEnergy σ i,actualPrecision σ i)) := by
  simp only [EncodedPrimalQueries.parameters,word_eq,mix_eq,energy_eq,precision_eq]

theorem sites_ge_four {m : Nat} (hm : 0<m) (i : Nat) : 4≤EncodedPrimalQueries.sites m i := by
  have h : 0<m*(i+1) := Nat.mul_pos hm (by omega)
  unfold EncodedPrimalQueries.sites
  omega

theorem compile_eq_ofFn {m : Nat} (σ : Equiv.Perm (Dart m)) :
    EncodedPrimalQueries.compile (m,rotationTable σ)=
      List.ofFn (fun i : Fin (GadgetSelection.queryCount m) =>
        EncodedPrimalQueries.family (m,rotationTable σ) i.val) := by
  unfold EncodedPrimalQueries.compile
  rw [queryCount_eq,←EncodedGadgetTableSemantics.map_finRange_val,List.map_map,List.ofFn_eq_map]
  simp only [Function.comp_def]

#print axioms queryCount_eq
#print axioms softGuard_eq
#print axioms oracleGuard_eq
#print axioms parameters_eq
#print axioms compile_eq_ofFn
end Color.EncodedPrimalQueriesSemantics
