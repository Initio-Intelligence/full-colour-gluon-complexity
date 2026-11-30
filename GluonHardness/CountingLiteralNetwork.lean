import GluonHardness.CountingNetworkSamples
import GluonHardness.CountingCoalitionChainAverage
import GluonHardness.CountingColorMixerStripCountingGraph

/-! Finite literal gadget fibers underlying the network samples. Each boundary
pair is counted once in Config; every piece then has that pair fixed. The
bijection from actual global vertex colorings to these compatible piece
assignments must be supplied by the global assembly proof. -/
noncomputable section
namespace CountingLiteralNetwork
open CountingProjectedNetwork CountingWheelPartition CountingNetworkSamples
open CubicIndependentMultiplicity
open scoped BigOperators
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable

def count {N M : Nat} (B : Boundary N M) (k n : Nat) : Nat :=
  ∑x : Config N M,if selectedCount (states x.1)=k then
    (∏e,CountingCoalitionChain.edgeCount (x.2 e).1.1 (x.2 e).1.2 (x.2 e).2.1 (x.2 e).2.2)*
    ∏d : Fin M × Fin 2,CountingColorMixerStripCounting.numberedCount n (B x.1 d) (inside x.2 d)
  else 0

abbrev Pieces {N M : Nat} (B : Boundary N M) (n : Nat) (x : Config N M) :=
  (∀e : Fin M,CountingCoalitionChain.FullFiber
    (x.2 e).1.1 (x.2 e).1.2 (x.2 e).2.1 (x.2 e).2.2) ×
  (∀d : Fin M × Fin 2,CountingColorMixerStripCounting.NumberedFiber n (B x.1 d) (inside x.2 d))

abbrev Fiber {N M : Nat} (B : Boundary N M) (k n : Nat) :=
  Σx : {x : Config N M // selectedCount (states x.1)=k},Pieces B n x.1

theorem fiber_card {N M : Nat} (B : Boundary N M) (k n : Nat) :
    Fintype.card (Fiber B k n)=count B k n := by
  simp only [Fiber,Fintype.card_sigma,Pieces,Fintype.card_prod,Fintype.card_pi]
  unfold count
  rw [← Finset.sum_filter]
  simpa only [CountingCoalitionChain.edgeCount,CountingColorMixerStripCounting.numberedCount] using
    (Finset.sum_subtype (Finset.univ.filter (fun x : Config N M => selectedCount (states x.1)=k))
      (by simp) (fun x : Config N M =>
        (∏e,CountingCoalitionChain.edgeCount (x.2 e).1.1 (x.2 e).1.2 (x.2 e).2.1 (x.2 e).2.2)*
        ∏d : Fin M × Fin 2,CountingColorMixerStripCounting.numberedCount n (B x.1 d) (inside x.2 d))).symm

theorem count_eq_sample {N M : Nat} (B : Boundary N M) (k r : Nat) (hr : 1≤r) :
    (count B k (2*r-1) : Rat)=sample B k r := by
  simp only [count,Nat.cast_sum,Nat.cast_ite,Nat.cast_mul,Nat.cast_prod,Nat.cast_zero,
    CountingCoalitionChain.edgeCount_rat_eq,CountingColorMixerStripCounting.numberedCount_fullPower,
    show 2*r-1+1=2*r by omega,sample,weight]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hk : selectedCount (states x.1)=k <;> simp only [hk,ite_true,ite_false,zero_mul]
  rfl

theorem fiber_card_sample {N M : Nat} (B : Boundary N M) (k r : Nat) (hr : 1≤r) :
    (Fintype.card (Fiber B k (2*r-1)) : Rat)=sample B k r := by
  rw [fiber_card,count_eq_sample B k r hr]

#print axioms fiber_card
#print axioms count_eq_sample
end CountingLiteralNetwork
