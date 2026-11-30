import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-! Local degree-three completion gadget: K4 with one edge subdivided.
Global planar assembly and the SAT source reduction are separate obligations. -/
namespace IndependentSetRegularizer
open scoped BigOperators

def edges : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def independent (s : Fin 5 → Bool) : Prop :=
  ∀ e∈edges,¬(s e.1=true ∧ s e.2=true)

instance (s : Fin 5 → Bool) : Decidable (independent s) := by
  unfold independent
  infer_instance

def size (s : Fin 5 → Bool) : Nat := ∑ i : Fin 5,if s i then 1 else 0

theorem size_le_two : ∀ s : Fin 5 → Bool,independent s → size s≤2 := by decide +kernel

def avoidTerminal : Fin 5 → Bool := ![false,true,true,false,false]
def useTerminal : Fin 5 → Bool := ![true,false,false,true,false]

theorem avoidTerminal_correct : independent avoidTerminal ∧ size avoidTerminal=2 ∧
    avoidTerminal 0=false := by decide +kernel

theorem useTerminal_correct : independent useTerminal ∧ size useTerminal=2 ∧
    useTerminal 0=true := by decide +kernel

def degree (v : Fin 5) : Nat :=
  ((edges.filter (fun e => decide (e.1=v))).length+
    (edges.filter (fun e => decide (e.2=v))).length)

theorem degrees : degree 0=2 ∧ ∀ v : Fin 5,v≠0 → degree v=3 := by decide +kernel

#print axioms size_le_two
#print axioms avoidTerminal_correct
#print axioms useTerminal_correct
#print axioms degrees

abbrev Vertex (N D : Nat) := Fin N ⊕ (Fin D × Fin 5)

def compiledIndependent {N M D : Nat} (left right : Fin M → Fin N)
    (attach : Fin D → Fin N) (s : Vertex N D → Bool) : Prop :=
  (∀ j,¬(s (.inl (left j))=true ∧ s (.inl (right j))=true)) ∧
  (∀ d,independent (fun a => s (.inr (d,a)))) ∧
  (∀ d,¬(s (.inl (attach d))=true ∧ s (.inr (d,0))=true))

def totalSize {N D : Nat} (s : Vertex N D → Bool) : Nat :=
  ∑ a : Vertex N D,if s a then 1 else 0

theorem totalSize_eq {N D : Nat} (s : Vertex N D → Bool) :
    totalSize s=(∑ i : Fin N,if s (.inl i) then 1 else 0)+
      ∑ d : Fin D,size (fun a => s (.inr (d,a))) := by
  simp only [totalSize,Vertex,Fintype.sum_sum_type,Fintype.sum_prod_type,size]

def witness {N D : Nat} (s : Fin N → Bool) : Vertex N D → Bool :=
  Sum.elim s (fun da => avoidTerminal da.2)

theorem witness_independent {N M D : Nat} (left right : Fin M → Fin N)
    (attach : Fin D → Fin N) (s : Fin N → Bool)
    (hs : ∀ j,¬(s (left j)=true ∧ s (right j)=true)) :
    compiledIndependent left right attach (witness s) := by
  refine ⟨hs,?_,?_⟩
  · intro d
    exact avoidTerminal_correct.1
  · intro d
    simp [witness,avoidTerminal]

theorem witness_size {N D : Nat} (s : Fin N → Bool) :
    totalSize (witness (D := D) s)=(∑ i : Fin N,if s i then 1 else 0)+2*D := by
  rw [totalSize_eq]
  simp only [witness,Sum.elim_inl,Sum.elim_inr,avoidTerminal_correct.2.1,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  change (∑ i : Fin N,if s i then 1 else 0)+D*2=(∑ i : Fin N,if s i then 1 else 0)+2*D
  omega

/-- Every attachment contributes exactly two to the optimum independently
of the selected state of its source vertex. -/
theorem threshold_equivalence {N M D : Nat} (left right : Fin M → Fin N)
    (attach : Fin D → Fin N) (K : Nat) :
    (∃ s : Vertex N D → Bool,compiledIndependent left right attach s ∧ K+2*D≤totalSize s) ↔
    (∃ s : Fin N → Bool,(∀ j,¬(s (left j)=true ∧ s (right j)=true)) ∧
      K≤∑ i : Fin N,if s i then 1 else 0) := by
  constructor
  · rintro ⟨s,hs,hk⟩
    refine ⟨(fun i => s (.inl i)),hs.1,?_⟩
    have hb : (∑ d : Fin D,size (fun a => s (.inr (d,a))))≤2*D := by
      calc
        _ ≤ ∑ d : Fin D,(2 : Nat) := Finset.sum_le_sum (fun d _ => size_le_two _ (hs.2.1 d))
        _ = _ := by simp [Nat.mul_comm]
    rw [totalSize_eq] at hk
    change K≤∑ i : Fin N,if s (.inl i) then 1 else 0
    omega
  · rintro ⟨s,hs,hk⟩
    exact ⟨witness s,witness_independent left right attach s hs,by rw [witness_size]; omega⟩

#print axioms threshold_equivalence
end IndependentSetRegularizer
