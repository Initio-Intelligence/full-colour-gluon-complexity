import GluonHardness.CubicRegularizerRibbonGraph
import GluonHardness.ISRegularizerSemantics
import GluonHardness.GraphRibbonTransport

/-! A single ribbon attachment has exactly the literal list appended by the
existing degree-deficit compiler. No new executed graph compiler is used. -/
noncomputable section
namespace SourceCountingReduction.CubicRegularizerRibbon
open Color.MedialNetwork VariableSubdivision SubdivisionInterpolation
open EncodedCNFIndependent EncodedISRegularizer ISRegularizerSemantics

def listedGraph (N : Nat) (es : List Edge) (h : Valid N es) : EdgeList N es.length :=
  ⟨ISRegularizerSemantics.left N es h,ISRegularizerSemantics.right N es h⟩

def appendEdges (N : Nat) (es : List Edge) (v : Nat) : List Edge :=
  es++gadgetEdges N v 0

theorem gadget_length (N v d : Nat) : (gadgetEdges N v d).length=8 := by
  simp [gadgetEdges,localEdges]

theorem append_length (N : Nat) (es : List Edge) (v : Nat) :
    (appendEdges N es v).length=es.length+8 := by
  simp only [appendEdges,List.length_append,gadget_length]

theorem append_valid (N : Nat) (es : List Edge) (h : Valid N es) (v : Fin N) :
    Valid (N+5) (appendEdges N es v.val) := by
  intro e he
  rcases List.mem_append.mp he with he|he
  · have hh := h e he
    exact ⟨by omega,by omega,hh.2.2⟩
  · have hv := v.isLt
    simp only [gadgetEdges,localEdges,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;>
      exact ⟨by omega,by omega,by omega⟩

theorem graph_new_left_val {N m : Nat} {g : EdgeList N m} (R : GraphRibbon g)
    (a : Dart m) (i : Fin 8) :
    ((graph R a).left (Fin.natAdd m i)).val=
      ((gadgetEdges N (R.label a).val 0).getD i.val (0,0)).1 := by
  rw [graph_new_left]
  fin_cases i <;> simp [Tile.graph,Tile.endpoints,Tile.edges,tileLabel,gadgetEdges,localEdges]

theorem graph_new_right_val {N m : Nat} {g : EdgeList N m} (R : GraphRibbon g)
    (a : Dart m) (i : Fin 8) :
    ((graph R a).right (Fin.natAdd m i)).val=
      ((gadgetEdges N (R.label a).val 0).getD i.val (0,0)).2 := by
  rw [graph_new_right]
  fin_cases i <;> simp [Tile.graph,Tile.endpoints,Tile.edges,tileLabel,gadgetEdges,localEdges]

def appendIndex (N : Nat) (es : List Edge) (v : Nat) :
    Fin (appendEdges N es v).length ≃ Fin (es.length+8) := finCongr (append_length N es v)

theorem append_get_old (N : Nat) (es : List Edge) (v : Nat) (i : Fin es.length) :
    (appendEdges N es v).get ((appendIndex N es v).symm (Fin.castAdd 8 i))=es.get i := by
  change (es++gadgetEdges N v 0)[i.val] = es[i.val]
  exact List.getElem_append_left i.isLt

theorem append_get_new (N : Nat) (es : List Edge) (v : Nat) (i : Fin 8) :
    (appendEdges N es v).get ((appendIndex N es v).symm (Fin.natAdd es.length i))=
      (gadgetEdges N v 0).getD i.val (0,0) := by
  have hi : i.val<(gadgetEdges N v 0).length := by rw [gadget_length]; exact i.isLt
  have hi2 : es.length+i.val < (es++gadgetEdges N v 0).length := by simpa only [List.length_append] using Nat.add_lt_add_left hi es.length
  change (es++gadgetEdges N v 0)[es.length+i.val] = (gadgetEdges N v 0).getD i.val (0,0)
  rw [List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  exact (List.getD_eq_getElem _ _ hi).symm

def appendRibbon (N : Nat) (es : List Edge) (h : Valid N es)
    (R : GraphRibbon (listedGraph N es h)) (v : Fin N) :
    GraphRibbon (listedGraph (N+5) (appendEdges N es v.val) (append_valid N es h v)) := by
  let a := Classical.choose (R.surjective v)
  have ha := Classical.choose_spec (R.surjective v)
  apply GraphRibbonTransport.transportEdges (ribbon R a) (Equiv.refl _)
    (appendIndex N es v.val) (fun _ => false)
  · intro i
    obtain ⟨j,rfl⟩ := (appendIndex N es v.val).symm.surjective i
    simp only [Equiv.apply_symm_apply,Bool.false_eq_true,ite_false,Equiv.refl_apply]
    refine Fin.addCases ?_ ?_ j
    · intro k
      apply Fin.ext
      rw [graph_old_left]
      change (es.get k).1=((appendEdges N es v.val).get ((appendIndex N es v.val).symm (Fin.castAdd 8 k))).1
      rw [append_get_old]
    · intro k
      apply Fin.ext
      rw [graph_new_left_val,ha]
      change ((gadgetEdges N v.val 0).getD k.val (0,0)).1=
        ((appendEdges N es v.val).get ((appendIndex N es v.val).symm (Fin.natAdd es.length k))).1
      rw [append_get_new]
  · intro i
    obtain ⟨j,rfl⟩ := (appendIndex N es v.val).symm.surjective i
    simp only [Equiv.apply_symm_apply,Bool.false_eq_true,ite_false,Equiv.refl_apply]
    refine Fin.addCases ?_ ?_ j
    · intro k
      apply Fin.ext
      rw [graph_old_right]
      change (es.get k).2=((appendEdges N es v.val).get ((appendIndex N es v.val).symm (Fin.castAdd 8 k))).2
      rw [append_get_old]
    · intro k
      apply Fin.ext
      rw [graph_new_right_val,ha]
      change ((gadgetEdges N v.val 0).getD k.val (0,0)).2=
        ((appendEdges N es v.val).get ((appendIndex N es v.val).symm (Fin.natAdd es.length k))).2
      rw [append_get_new]

#print axioms appendRibbon
#print axioms append_get_old
#print axioms append_get_new
end SourceCountingReduction.CubicRegularizerRibbon
