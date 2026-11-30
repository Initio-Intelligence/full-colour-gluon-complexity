import GluonHardness.HamiltonianGadgetCuts

/-! Local cycle constraints for the bipartite required-edge and exclusive-or
gadgets of Akiyama, Nishizeki and Saito, and a cube-minus-edge clause selector
for positive exact-one SAT. Edge numbers in each row are the incident edges. -/
namespace HamiltonianPortGadgets
open Finset Equiv SimpleGraph HamiltonianGadgetRows
structure Fragment where
  rows : List Row
  cuts : List (Finset ℕ)
  forced : Finset ℕ

def surviving (f : Fragment) : List (Finset ℕ) :=
  (models f.rows).filter fun m => f.forced⊆m ∧ ∀ s∈f.cuts,(m ∩ cutEdges f.rows s).Nonempty

theorem survives {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (f : Fragment)
    (o : Occurrence f.rows G) (p : Perm V) (hc : 3≤Fintype.card V)
    (hp : p.IsCycleOn (univ : Finset V)) (ha : ∀ v,G.Adj v (p v))
    (hf : f.forced⊆selected p o) (hs : ∀ s∈f.cuts, ∃ i : Fin f.rows.length,i.val∈s) :
    selected p o∈surviving f :=
  List.mem_filter.mpr ⟨tour_model p o hc hp ha,decide_eq_true ⟨hf,fun s h => tour_cut o p hp ha s (hs s h)⟩⟩

def required : Fragment where
  rows := [(0,1,12),(0,2,4),(2,3,5),(1,3,6),(4,7,9),(5,7,8),(6,8,10),(9,10,11),(11,13,14)]
  cuts := [{0,1,2,3,4,5,6,7}]
  forced := ∅

def exclusive : Fragment where
  rows := [(0,6,10),(0,1,7),(1,2,8),(2,9,11),(3,6,12),(3,4,7),(4,5,8),(5,9,13)]
  cuts := [{0,1,4,5},{0,1,2,4,5,6},{1,2,3,5,6,7},{1,2,5,6},{0,1,2,3,4,5,6,7}]
  forced := {6,9}

def clause : Fragment where
  rows := [(0,1,11),(2,3,12),(0,4,5),(2,4,6),(1,7,8),(3,7,9),(5,8,10),(6,9,10)]
  cuts := [{2,3,6,7},{4,5,6,7},{0,1,2,3,4,5,6,7}]
  forced := {7}

def requiredOK (m : Finset ℕ) : Bool := decide (12∈m ∧ (13∈m ↔ 14∉m))
def exclusiveOK (m : Finset ℕ) : Bool :=
  decide ((10∈m ↔ 11∈m) ∧ (12∈m ↔ 13∈m) ∧ (10∈m ↔ 12∉m))
def clauseOK (m : Finset ℕ) : Bool :=
  decide (11∈m ∧ 12∈m ∧ (({0,4,2} : Finset ℕ) \ m).card=1)

set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

theorem required_check : (surviving required).all requiredOK=true := by decide +kernel
theorem exclusive_check : (surviving exclusive).all exclusiveOK=true := by decide +kernel
theorem clause_check : (surviving clause).all clauseOK=true := by decide +kernel

theorem cuts_inhabited (f) (hf : f=required ∨ f=exclusive ∨ f=clause) :
    ∀ s∈f.cuts,∃ i : Fin f.rows.length,i.val∈s := by
  rcases hf with rfl|rfl|rfl <;> decide

section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable (p : Perm V) (hc : 3≤Fintype.card V) (hp : p.IsCycleOn (univ : Finset V)) (ha : ∀ v,G.Adj v (p v))

include hc hp ha

theorem required_edge (o : Occurrence required.rows G) :
    12∈selected p o ∧ (13∈selected p o ↔ 14∉selected p o) := by
  have h := survives required o p hc hp ha (empty_subset _) (cuts_inhabited _ (Or.inl rfl))
  exact of_decide_eq_true (List.all_eq_true.mp required_check _ h)

theorem xor_lanes (o : Occurrence exclusive.rows G) (hf : exclusive.forced⊆selected p o) :
    (10∈selected p o ↔ 11∈selected p o) ∧ (12∈selected p o ↔ 13∈selected p o) ∧
    (10∈selected p o ↔ 12∉selected p o) := by
  have h := survives exclusive o p hc hp ha hf (cuts_inhabited _ (Or.inr (Or.inl rfl)))
  exact of_decide_eq_true (List.all_eq_true.mp exclusive_check _ h)

theorem clause_one (o : Occurrence clause.rows G) (hf : clause.forced⊆selected p o) :
    11∈selected p o ∧ 12∈selected p o ∧ (({0,4,2} : Finset ℕ) \ selected p o).card=1 := by
  have h := survives clause o p hc hp ha hf (cuts_inhabited _ (Or.inr (Or.inr rfl)))
  exact of_decide_eq_true (List.all_eq_true.mp clause_check _ h)

end
end HamiltonianPortGadgets
