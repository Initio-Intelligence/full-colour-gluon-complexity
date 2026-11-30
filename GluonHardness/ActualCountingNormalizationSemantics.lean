import GluonHardness.ActualCountingNormalization
import GluonHardness.CountingNetworkSamples

/-! The actual interpolation and computed-factor division recover the exact
independent-set count from the specified finite-network sample counts. The
literal compiled graph equality remains an explicit integration obligation. -/
namespace SourceCountingReduction.ActualCountingNormalization
open CountingProjectedNetwork CountingWheelPartition CountingNetworkSamples
set_option maxHeartbeats 1000000

theorem recover_correct {N M : Nat}
    (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (B : Boundary N M)
    (hB : ∀v d,decide ((B v d).1=(B v d).2)=states v (ι d).1)
    (k : Nat) (counts : List Nat)
    (hc : ∀i : Fin (2*M+1),(counts.getD i.val 0 : Rat)=sample B k (i.val+1)) :
    recover ((N,M,k),counts)=independentCount ι k := by
  unfold recover
  refine ActualMixerInterpolation.recoverNat_correct (2*M) counts (polynomial B k)
    (degree_bound B k) ?_ (normalizationFactor (N,M,k)) (normalizationFactor_valid _)
    (normalizationFactor_pos _) (independentCount ι k) ?_
  · intro i
    rw [hc i,sample_node]
  · rw [normalizationFactor_value]
    exact top_coefficient ι B hB k

theorem recover_wheel {N M : Nat}
    (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (k : Nat) (counts : List Nat)
    (hc : ∀i : Fin (2*M+1),(counts.getD i.val 0 : Rat)=sample (wheelBoundary ι) k (i.val+1)) :
    recover ((N,M,k),counts)=independentCount ι k :=
  recover_correct ι (wheelBoundary ι) (wheelBoundary_state ι) k counts hc

#print axioms recover_correct
#print axioms recover_wheel
end SourceCountingReduction.ActualCountingNormalization
