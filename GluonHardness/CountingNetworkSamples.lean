import GluonHardness.CountingProjectedNetwork
import GluonHardness.ActualMixerInterpolationSemantics

/-! Exact samples of the finite color network and their executed interpolation.
The remaining physical compiler bridge must identify its literal coloring count
with `sample`; that equality is not asserted by this module. -/
noncomputable section
namespace CountingNetworkSamples
open CountingProjectedNetwork CountingColorMixerMatrix
open CountingColorMixerTransfer CountingWheelPartition
open scoped BigOperators
set_option maxHeartbeats 1000000

def sample {N M : Nat} (B : Boundary N M) (k r : Nat) : Rat :=
  ∑x : Config N M,weight k x * ∏d : Fin M × Fin 2,
    fullPower (2*r) (delta (inside x.2 d)) (B x.1 d)

theorem sample_eq {N M : Nat} (B : Boundary N M) (k r : Nat) (hr : 1≤r) :
    sample B k r = (63 : Rat)^(4*r*(2*M))*
      (polynomial B k).eval ((63 : Rat)^(2*r)) := by
  have he (l t : CountingProjectedNetwork.Pair) :
      fullPower (2*r) (delta t) l = (63 : Rat)^(4*r)*
        ((63 : Rat)^(2*r)*projectEntry l t+residualEntry l t) := by
    have h := fullPower_entry (q := 64) (by decide) l t r hr
    norm_num only [Nat.cast_ofNat,show (64 : Rat)-1=63 by norm_num] at h
    exact h
  simp only [sample,he,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_prod,Fintype.card_fin,← pow_mul]
  rw [polynomial,CountingMixerPolynomial.eval_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [projected,remainder]
  rw [Nat.mul_comm M 2]
  ring

theorem sample_node {N M : Nat} (B : Boundary N M) (k i : Nat) :
    sample B k (i+1) = (63 : Rat)^(4*(i+1)*(2*M))*
      (polynomial B k).eval (CountingMixerPolynomial.node i) := by
  rw [CountingMixerPolynomial.node_eq_mixer_parameter]
  exact sample_eq B k (i+1) (by omega)

/-- The executed rational interpolation returns the normalized independent-set
coefficient whenever its integer inputs are the specified network samples. -/
theorem recover_coefficient {N M : Nat}
    (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (B : Boundary N M)
    (hB : ∀v d,decide ((B v d).1=(B v d).2)=states v (ι d).1)
    (k : Nat) (counts : List Nat)
    (hc : ∀i : Fin (2*M+1),(counts.getD i.val 0 : Rat)=sample B k (i.val+1)) :
    SourceCountingReduction.RationalInterpolationRuntime.value
      (SourceCountingReduction.ActualMixerInterpolation.recover (2*M,counts)) =
      factor N M k * (independentCount ι k : Rat) := by
  rw [SourceCountingReduction.ActualMixerInterpolation.recover_correct
    (2*M) counts (polynomial B k) (degree_bound B k)]
  · exact top_coefficient ι B hB k
  · intro i
    rw [hc i,sample_node]

#print axioms sample_eq
#print axioms recover_coefficient
end CountingNetworkSamples
