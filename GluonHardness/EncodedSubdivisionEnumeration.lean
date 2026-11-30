import GluonHardness.EncodedSubdivision
import GluonHardness.FiniteBlockEnumeration
import GluonHardness.SubdivisionGraphRibbon

/-! Exact finite-block semantics of the executable list subdivision compiler. -/
namespace EncodedSubdivisionEnumeration
open VariableSubdivision

def natPair {e : Nat} {n : Fin e → Nat} (p : Σ i : Fin e,Fin (n i)) : Nat × Nat := (p.1.val,p.2.val)

theorem natPair_injective {e : Nat} (n : Fin e → Nat) : Function.Injective (@natPair e n) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have hi : i=j := Fin.ext (congrArg Prod.fst h)
  subst j
  have ha : a=b := Fin.ext (congrArg Prod.snd h)
  subst b
  rfl

theorem map_finRange (n : Nat) : (List.finRange n).map Fin.val=List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem map_range {α : Type*} (n : Nat) (f : Nat → α) :
    (List.range n).map f=List.ofFn (fun i : Fin n => f i.val) := by
  rw [← map_finRange,List.map_map,List.ofFn_eq_map]
  rfl

theorem blocks_correct {e : Nat} (n : Fin e → Nat) :
    EncodedSubdivision.blocks (List.ofFn n)=(FiniteBlockEnumeration.items n).map natPair := by
  unfold EncodedSubdivision.blocks
  rw [List.length_ofFn,← map_finRange,List.flatMap_map]
  simp only [List.getElem?_ofFn,Fin.isLt,dif_pos,Option.getD_some,Fin.eta]
  rw [List.flatMap,← List.ofFn_eq_map]
  simp only [map_range]
  simp only [FiniteBlockEnumeration.items,FiniteBlockEnumeration.block,List.map_flatten,List.map_ofFn,Function.comp_def]
  rfl

theorem idxOf_map_injective {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hf : Function.Injective f) (xs : List α) (x : α) :
    (xs.map f).idxOf (f x)=xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have hb : (f a == f x)=(a == x) := by
      apply Bool.eq_iff_iff.mpr
      exact (beq_iff_eq.trans hf.eq_iff).trans beq_iff_eq.symm
    simp only [List.map_cons,List.idxOf_cons,hb,ih]

theorem index_correct {e : Nat} (n : Fin e → Nat) (d : Σ i : Fin e,Fin (n i)) :
    (EncodedSubdivision.blocks (List.ofFn n)).idxOf (natPair d)=
      (FiniteBlockEnumeration.equivalence n d).val := by
  rw [blocks_correct]
  rw [idxOf_map_injective (@natPair e n) (natPair_injective n) (FiniteBlockEnumeration.items n) d]
  rfl

theorem length_correct {e : Nat} (n : Fin e → Nat) :
    (EncodedSubdivision.blocks (List.ofFn n)).length=∑ i : Fin e,n i := by
  rw [blocks_correct,List.length_map,FiniteBlockEnumeration.items_length]

/-- Explicit old-vertex and internal-block enumeration. -/
def vertexEquiv {v e : Nat} (n : Fin e → Nat) : Vertices v n ≃ Fin (v+∑ i : Fin e,n i) :=
  (Equiv.sumCongr (Equiv.refl _) (FiniteBlockEnumeration.equivalence n)).trans finSumFinEquiv

def edgeEquiv {e : Nat} (n : Fin e → Nat) : Edges n ≃ Fin (∑ i : Fin e,(n i+1)) :=
  FiniteBlockEnumeration.equivalence (fun i => n i+1)

def edgeValues {v e : Nat} (g : SubdivisionInterpolation.EdgeList v e) : List (Nat × Nat) :=
  List.ofFn (fun i => ((g.left i).val,(g.right i).val))

@[simp] theorem sizeAt {e : Nat} (n : Fin e → Nat) (i : Fin e) :
    (List.ofFn n)[i.val]?.getD 0=n i := by simp
@[simp] theorem edgeAt {v e : Nat} (g : SubdivisionInterpolation.EdgeList v e) (i : Fin e) :
    (edgeValues g)[i.val]?.getD (0,0)=((g.left i).val,(g.right i).val) := by simp [edgeValues]

theorem endpoint_correct {v e : Nat} (g : SubdivisionInterpolation.EdgeList v e) (n : Fin e → Nat)
    (i : Fin e) (j : Fin (n i+2)) :
    EncodedSubdivision.endpoint v (edgeValues g) (List.ofFn n) i.val j.val=
      (vertexEquiv n (position g n i j)).val := by
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [EncodedSubdivision.endpoint,vertexEquiv]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [EncodedSubdivision.endpoint,vertexEquiv,position_last]
    · have hj : j.val+1≠n i+1 := by have := j.isLt; omega
      simp only [Fin.val_succ,Fin.val_castSucc,EncodedSubdivision.endpoint,Nat.add_eq_zero_iff,
        Nat.one_ne_zero,and_false,ite_false,sizeAt,hj,EncodedSubdivision.internalIndex,Nat.add_sub_cancel,
        position_internal]
      change v+(EncodedSubdivision.blocks (List.ofFn n)).idxOf (natPair ⟨i,j⟩)=_
      rw [index_correct]
      rfl

theorem items_ordered {e : Nat} (n : Fin e → Nat) :
    FiniteBlockEnumeration.items n=List.ofFn (FiniteBlockEnumeration.equivalence n).symm := by
  apply List.ext_getElem
  · simp [FiniteBlockEnumeration.items_length]
  · intro i hi hi'
    rw [List.getElem_ofFn]
    rfl

theorem blocks_ordered {e : Nat} (n : Fin e → Nat) :
    EncodedSubdivision.blocks (List.ofFn n)=
      List.ofFn (fun i => natPair ((FiniteBlockEnumeration.equivalence n).symm i)) := by
  rw [blocks_correct,items_ordered,List.map_ofFn]
  rfl

@[simp] theorem lengths_ofFn {e : Nat} (n : Fin e → Nat) :
    EncodedSubdivision.lengths (List.ofFn n)=List.ofFn (fun i => n i+1) := by
  simp [EncodedSubdivision.lengths,List.map_ofFn,Function.comp_def]

def explicitGraph {v e : Nat} (g : SubdivisionInterpolation.EdgeList v e) (n : Fin e → Nat) :
    SubdivisionInterpolation.EdgeList (v+∑ i : Fin e,n i) (∑ i : Fin e,(n i+1)) where
  left i := vertexEquiv n (left g n ((edgeEquiv n).symm i))
  right i := vertexEquiv n (right g n ((edgeEquiv n).symm i))

theorem edgeList_correct {v e : Nat} (g : SubdivisionInterpolation.EdgeList v e) (n : Fin e → Nat) :
    EncodedSubdivision.edgeList v (edgeValues g) (List.ofFn n)=
      List.ofFn (fun i => (((explicitGraph g n).left i).val,((explicitGraph g n).right i).val)) := by
  unfold EncodedSubdivision.edgeList
  rw [lengths_ofFn,blocks_ordered,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  let d := (edgeEquiv n).symm i
  change (EncodedSubdivision.endpoint v (edgeValues g) (List.ofFn n) d.1.val d.2.val,
    EncodedSubdivision.endpoint v (edgeValues g) (List.ofFn n) d.1.val (d.2.val+1))=_
  exact Prod.ext (endpoint_correct g n d.1 d.2.castSucc) (endpoint_correct g n d.1 d.2.succ)

theorem vertexCount_correct {v e : Nat} (n : Fin e → Nat) :
    EncodedSubdivision.vertexCount v (List.ofFn n)=v+∑ i : Fin e,n i := by
  rw [EncodedSubdivision.vertexCount,length_correct]

#print axioms blocks_correct
#print axioms index_correct
#print axioms endpoint_correct
#print axioms edgeList_correct
#print axioms vertexCount_correct
end EncodedSubdivisionEnumeration
