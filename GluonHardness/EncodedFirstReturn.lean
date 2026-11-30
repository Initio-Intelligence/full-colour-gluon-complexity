import GluonHardness.CNFOrderedRuntime
import Complexity.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import GluonHardness.PermutationFirstReturn
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! Executable bounded first return on a literal permutation table. Clamping
keeps arbitrary malformed inputs bounded; a valid table is unchanged. This is
the runtime primitive for deleting grid darts in the drawing-order compiler. -/
namespace SourceCountingReduction.EncodedFirstReturn
open Turing.MultiTapeTM

def step (table : List Nat) (i : Nat) : Nat := min (table.getD i 0) table.length
def walk (table : List Nat) (i k : Nat) : Nat := (step table)^[k] i
def scan (table selected : List Nat) (i budget : Nat) : Option Nat :=
  ((List.range budget).map (fun k=>walk table i (k+1))).find? (fun j=>selected.contains j)
def next (table selected : List Nat) (i budget : Nat) : Nat :=
  (scan table selected i budget).getD i

theorem walk_bound (table : List Nat) (i k : Nat) : walk table i k ≤ i + table.length := by
  cases k with
  | zero => simp [walk]
  | succ k =>
    rw [walk,Function.iterate_succ_apply']
    exact (Nat.min_le_right _ _).trans (Nat.le_add_left _ _)

abbrev walkEncoding := encPair (encList encUnary) (encPair encUnary encUnary)
abbrev scanEncoding := encPair (encPair (encList encUnary) (encList encUnary)) (encPair encUnary encUnary)

@[fun_prop] theorem step_polytime : ComputableInPolyTime
    (fun p : List Nat × Nat=>step p.1 p.2) (encPair (encList encUnary) encUnary) encUnary := by
  unfold step
  fun_prop

@[fun_prop] theorem walk_polytime : ComputableInPolyTime
    (fun p : List Nat × (Nat × Nat)=>walk p.1 p.2.1 p.2.2) walkEncoding encUnary := by
  have hp : ComputableInPolyTime (fun p : List Nat × (Nat × Nat)=>p.1)
      walkEncoding (encList encUnary) := by fun_prop
  have hi : ComputableInPolyTime (fun p : List Nat × (Nat × Nat)=>p.2.1)
      walkEncoding encUnary := by fun_prop
  have hk : ComputableInPolyTime (fun p : List Nat × (Nat × Nat)=>p.2.2)
      walkEncoding encUnary := by fun_prop
  have hb : ComputableInPolyTime (fun p : List Nat × (Nat × Nat)=>p.2.1+p.1.length)
      walkEncoding encUnary := by fun_prop
  exact .of_tidy (ComputableTidilyInPolyTime.iterateWith hp.tidy hk.tidy hi.tidy step_polytime.tidy
    hb.tidy.polyBounded_length (fun p k _=>by
      simp only [encUnary_apply,List.length_replicate]
      exact walk_bound p.1 p.2.1 k))

@[fun_prop] theorem scan_polytime : ComputableInPolyTime
    (fun p : (List Nat × List Nat) × (Nat × Nat)=>scan p.1.1 p.1.2 p.2.1 p.2.2)
    scanEncoding (encOption encUnary) := by
  unfold scan
  apply ComputableInPolyTime.findWithInput (encA:=encUnary)
  · apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
    · fun_prop
    · exact walk_polytime.comp (show ComputableInPolyTime
        (fun p : ((List Nat × List Nat) × (Nat × Nat)) × Nat => (p.1.1.1,p.1.2.1,p.2+1))
        (encPair scanEncoding encUnary) walkEncoding by fun_prop)
  · simp only [List.contains_eq_any_beq]
    fun_prop

@[fun_prop] theorem next_polytime : ComputableInPolyTime
    (fun p : (List Nat × List Nat) × (Nat × Nat)=>next p.1.1 p.1.2 p.2.1 p.2.2)
    scanEncoding encUnary := by
  unfold next
  exact .of_tidy (scan_polytime.tidy.optionGetDWithInput (by fun_prop))

theorem step_eq {n : Nat} (σ : Equiv.Perm (Fin n)) (table : List Nat)
    (hlen : table.length=n) (ht : ∀i : Fin n,table.getD i.val 0=(σ i).val) (i : Fin n) :
    step table i.val=(σ i).val := by
  rw [step,ht,hlen,Nat.min_eq_left (Nat.le_of_lt (σ i).isLt)]

theorem walk_eq {n : Nat} (σ : Equiv.Perm (Fin n)) (table : List Nat)
    (hlen : table.length=n) (ht : ∀i : Fin n,table.getD i.val 0=(σ i).val) (i : Fin n) (k : Nat) :
    walk table i.val k=((σ^k) i).val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [walk,Function.iterate_succ_apply']
    change step table (walk table i.val k)=_
    rw [ih,step_eq σ table hlen ht,pow_succ',Equiv.Perm.mul_apply]

theorem scan_eq {n : Nat} (σ : Equiv.Perm (Fin n)) (table selected : List Nat)
    (hlen : table.length=n) (ht : ∀i : Fin n,table.getD i.val 0=(σ i).val)
    (S : Finset (Fin n)) (hsel : ∀i : Fin n,i.val∈selected ↔ i∈S)
    (x : S) (budget : Nat) (hb : PermutationFirstReturn.time σ S x ≤ budget) :
    scan table selected x.val.val budget=some ((PermutationFirstReturn.restrict σ S x).val.val) := by
  classical
  let t := PermutationFirstReturn.time σ S x
  have hp : 0<t := PermutationFirstReturn.time_pos σ S x
  have hm : (σ^t) x.val∈S := PermutationFirstReturn.time_mem σ S x
  change scan table selected x.val.val budget=some (((σ^t) x.val).val)
  apply List.find?_eq_some_iff_getElem.mpr
  refine ⟨?_,t-1,by simp only [List.length_map,List.length_range]; dsimp [t] at *; omega,?_,?_⟩
  · simpa only [List.contains_iff_mem] using (hsel _).mpr hm
  · simp only [List.getElem_map,List.getElem_range]
    have h : t-1+1=t := by omega
    rw [h,walk_eq σ table hlen ht]
  · intro j hj
    simp only [List.getElem_map,List.getElem_range,walk_eq σ table hlen ht]
    have hn : ((σ^(j+1)) x.val).val∉selected := by
      intro hmem
      exact PermutationFirstReturn.before_time σ S x (Nat.zero_lt_succ j) (by dsimp [t] at hj; omega)
        ((hsel _).mp hmem)
    simpa using hn

theorem next_eq {n : Nat} (σ : Equiv.Perm (Fin n)) (table selected : List Nat)
    (hlen : table.length=n) (ht : ∀i : Fin n,table.getD i.val 0=(σ i).val)
    (S : Finset (Fin n)) (hsel : ∀i : Fin n,i.val∈selected ↔ i∈S)
    (x : S) (budget : Nat) (hb : PermutationFirstReturn.time σ S x ≤ budget) :
    next table selected x.val.val budget=(PermutationFirstReturn.restrict σ S x).val.val := by
  rw [next,scan_eq σ table selected hlen ht S hsel x budget hb]
  rfl

theorem time_le_card {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (S : Finset α) (x : S) :
    PermutationFirstReturn.time σ S x ≤ Fintype.card α := by
  have hp := Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x.val)
  have he : (σ^(Function.minimalPeriod σ x.val)) x.val=x.val := by
    have hh := Function.isPeriodicPt_minimalPeriod σ x.val
    change (σ : α → α)^[Function.minimalPeriod σ x.val] x.val=x.val at hh
    simpa only [Equiv.Perm.coe_pow] using hh
  exact (PermutationFirstReturn.time_le σ S x hp (by rw [he]; exact x.property)).trans Function.minimalPeriod_le_card

theorem next_card_eq {n : Nat} (σ : Equiv.Perm (Fin n)) (table selected : List Nat)
    (hlen : table.length=n) (ht : ∀i : Fin n,table.getD i.val 0=(σ i).val)
    (S : Finset (Fin n)) (hsel : ∀i : Fin n,i.val∈selected ↔ i∈S) (x : S) :
    next table selected x.val.val table.length=(PermutationFirstReturn.restrict σ S x).val.val := by
  apply next_eq σ table selected hlen ht S hsel x
  simpa only [Fintype.card_fin,hlen] using time_le_card σ S x

def compile (table selected : List Nat) : List Nat :=
  selected.map (fun i=>next table selected i table.length)

@[fun_prop] theorem compile_polytime : ComputableInPolyTime
    (fun p : List Nat × List Nat=>compile p.1 p.2)
    (encPair (encList encUnary) (encList encUnary)) (encList encUnary) := by
  unfold compile
  apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · exact next_polytime.comp (show ComputableInPolyTime
      (fun p : (List Nat × List Nat) × Nat=>(p.1,(p.2,p.1.1.length)))
      (encPair (encPair (encList encUnary) (encList encUnary)) encUnary) scanEncoding by fun_prop)

#print axioms next_polytime
#print axioms walk_eq
#print axioms next_eq
#print axioms time_le_card
#print axioms compile_polytime
end SourceCountingReduction.EncodedFirstReturn
