import GluonHardness.CountingWheelPartition
import GluonHardness.CountingColorMixerMatrix
import GluonHardness.CountingMixerPolynomial

/-! The leading coefficient of the explicit finite color network equals the
known wheel/edge factor times the fixed-size independent-set count. Boundary
matching and equality of this network to the actual compiled graph remain
separate interfaces, not assumptions hidden in the count. -/
noncomputable section
namespace CountingProjectedNetwork
open CountingColorMixerMatrix CountingCoalitionAverage CountingWheelPartition
open CubicIndependentMultiplicity
open scoped BigOperators
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable

abbrev Pair := CountingCoalitionTransfer.Pair 64
abbrev Interior (M : Nat) := Fin M → Pair × Pair
abbrev Config (N M : Nat) := CountingWheelPartition.Config N × Interior M
abbrev Boundary (N M : Nat) := CountingWheelPartition.Config N → Fin M × Fin 2 → Pair

def inside {M : Nat} (z : Interior M) (d : Fin M × Fin 2) : Pair :=
  if d.2=0 then (z d.1).1 else (z d.1).2

def weight {N M : Nat} (k : Nat) (x : Config N M) : Rat :=
  if selectedCount (states x.1)=k then ∏e,edgeKernel (x.2 e).1 (x.2 e).2 else 0

def projected {N M : Nat} (B : Boundary N M) (x : Config N M) (d : Fin M × Fin 2) : Rat :=
  projectEntry (B x.1 d) (inside x.2 d)

def remainder {N M : Nat} (B : Boundary N M) (x : Config N M) (d : Fin M × Fin 2) : Rat :=
  residualEntry (B x.1 d) (inside x.2 d)

def polynomial {N M : Nat} (B : Boundary N M) (k : Nat) : Polynomial Rat :=
  CountingMixerPolynomial.polynomial (weight k) (projected B) (remainder B)

theorem interior_sum {N M : Nat} (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3))
    (B : Boundary N M)
    (hB : ∀v d,decide ((B v d).1=(B v d).2)=states v (ι d).1)
    (v : CountingWheelPartition.Config N) :
    (∑z : Interior M,(∏e,edgeKernel (z e).1 (z e).2)*
      ∏d : Fin M × Fin 2,projectEntry (B v d) (inside z d)) = edgeProduct ι (states v) := by
  have hp (z : Interior M) : (∏d : Fin M × Fin 2,projectEntry (B v d) (inside z d)) =
      ∏e,projectEntry (B v (e,0)) (z e).1 * projectEntry (B v (e,1)) (z e).2 := by
    simp [Fintype.prod_prod_type,Fin.prod_univ_succ,inside]
  simp_rw [hp,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (e : Fin M) (uv : Pair × Pair) =>
    edgeKernel uv.1 uv.2 * (projectEntry (B v (e,0)) uv.1 * projectEntry (B v (e,1)) uv.2))]
  apply Finset.prod_congr rfl
  intro e _
  have he := both_project_matrix edgeKernel (B v (e,0)) (B v (e,1))
  rw [both_project_64,hB v (e,0),hB v (e,1)] at he
  simpa only [mul_assoc] using he.symm

theorem top_coefficient {N M : Nat} (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3))
    (B : Boundary N M)
    (hB : ∀v d,decide ((B v d).1=(B v d).2)=states v (ι d).1) (k : Nat) :
    (polynomial B k).coeff (2*M) = factor N M k * (independentCount ι k : Rat) := by
  have hn : Fintype.card (Fin M × Fin 2)=2*M := by simp [Nat.mul_comm]
  rw [polynomial,← hn,CountingMixerPolynomial.top_coefficient,Fintype.sum_prod_type]
  rw [← partition_count ι k]
  unfold partition
  apply Finset.sum_congr rfl
  intro v _
  by_cases hk : selectedCount (states v)=k
  · simp only [weight,hk,ite_true,projected]
    exact interior_sum ι B hB v
  · simp [weight,hk]

theorem degree_bound {N M : Nat} (B : Boundary N M) (k : Nat) :
    (polynomial B k).natDegree≤2*M := by
  simpa [polynomial,Nat.mul_comm] using
    CountingMixerPolynomial.degree_bound (weight (N := N) (M := M) k) (projected B) (remainder B)

/-- Explicit wheel ports; swapping either ordered pair preserves this state
interface, so an oriented compiler may use the corresponding swapped pair. -/
def wheelBoundary {N M : Nat} (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) : Boundary N M :=
  fun v d => port v (ι d).1 (ι d).2

theorem wheelBoundary_state {N M : Nat} (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3))
    (v : CountingWheelPartition.Config N) (d : Fin M × Fin 2) :
    decide ((wheelBoundary ι v d).1=(wheelBoundary ι v d).2)=states v (ι d).1 :=
  port_state v (ι d).1 (ι d).2

theorem wheel_top_coefficient {N M : Nat} (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (k : Nat) :
    (polynomial (wheelBoundary ι) k).coeff (2*M) = factor N M k * (independentCount ι k : Rat) :=
  top_coefficient ι (wheelBoundary ι) (wheelBoundary_state ι) k

#print axioms top_coefficient
#print axioms wheel_top_coefficient
end CountingProjectedNetwork
