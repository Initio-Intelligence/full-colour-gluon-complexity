import GluonHardness.EncodedGadgetTable
import GluonHardness.EncodedColoredWordSemantics

noncomputable section
namespace Color.EncodedGadgetTableSemantics
open ThreeLayerTrace EdgeColoredGadget EncodedColoredWordSemantics

def wireTable {m e : ℕ} (W : ClosedFourWiring m e) : List EncodedGadgetTable.Wire :=
  List.ofFn (fun edge : Fin e =>
    (((W.symm (edge,0)).1.val,(W.symm (edge,0)).2.val),
     ((W.symm (edge,1)).1.val,(W.symm (edge,1)).2.val)))

theorem internal_endpoint {m e : ℕ} (W : ClosedFourWiring m e)
    (i : Fin m) (j : Fin 7) (s : Fin 2) :
    ((expandedCubicGraph W).incidence.symm (expandedEdgeEquiv (Sum.inl (i,j)),s)).1 =
      finProdFinEquiv (i,(ladderPortInv (Sum.inl (j,s))).1) := by
  unfold expandedCubicGraph
  simp only [Equiv.symm_trans_apply,Equiv.symm_apply_apply,
    Equiv.prodCongr_symm,Equiv.prodCongr_apply,Equiv.refl_symm,Equiv.refl_apply,
    Equiv.symm_symm,Prod.map_apply]
  rfl

theorem external_endpoint {m e : ℕ} (W : ClosedFourWiring m e)
    (edge : Fin e) (s : Fin 2) :
    ((expandedCubicGraph W).incidence.symm (expandedEdgeEquiv (Sum.inr edge),s)).1 =
      finProdFinEquiv ((W.symm (edge,s)).1,(ladderPortInv (Sum.inr (W.symm (edge,s)).2)).1) := by
  unfold expandedCubicGraph
  simp only [Equiv.symm_trans_apply,Equiv.symm_apply_apply,
    Equiv.prodCongr_symm,Equiv.prodCongr_apply,Equiv.refl_symm,Equiv.refl_apply,
    Equiv.symm_symm,Prod.map_apply]
  rfl

theorem expandRecord_eq {m e : ℕ} (W : ClosedFourWiring m e)
    (edge : Fin (m*7+e)) :
    EncodedGadgetTable.expandRecord m (wireTable W) edge.val =
      ((expandedEdgeLabel edge).val,
       (((colorOrderedGraph W).incidence.symm (edge,0)).1.val,
        ((colorOrderedGraph W).incidence.symm (edge,1)).1.val)) := by
  obtain ⟨x,rfl⟩ := expandedEdgeEquiv.surjective edge
  cases x with
  | inl x =>
    rcases x with ⟨i,j⟩
    have hi := i.isLt
    have hj := j.isLt
    have hv : (expandedEdgeEquiv (Sum.inl (i,j)) : Fin (m*7+e)).val = j.val+7*i.val := rfl
    have hlt : j.val+7*i.val < m*7 := by omega
    rw [colorOrdered_endpoint_vertex, colorOrdered_endpoint_vertex,
      internal_endpoint, internal_endpoint]
    simp only [EncodedGadgetTable.expandRecord, hv, hlt, if_pos,
      expandedEdgeLabel, Equiv.symm_apply_apply]
    have hd : (j.val+7*i.val)/7 = i.val := by omega
    have hm : (j.val+7*i.val)%7 = j.val := by omega
    rw [hd,hm]
    fin_cases j <;> simp [EncodedGadgetTable.internalLabel,
      EncodedGadgetTable.internalLeft,EncodedGadgetTable.internalRight,
      EdgeColoredGadget.internalLabel,ladderPortInv,finProdFinEquiv, Nat.add_comm]
  | inr edge =>
    have hv : (expandedEdgeEquiv (Sum.inr edge) : Fin (m*7+e)).val = m*7+edge.val := rfl
    rw [colorOrdered_endpoint_vertex, colorOrdered_endpoint_vertex,
      external_endpoint, external_endpoint]
    simp only [EncodedGadgetTable.expandRecord, hv, Nat.not_lt_of_ge (Nat.le_add_right _ _),
      if_false, Nat.add_sub_cancel_left, expandedEdgeLabel, Equiv.symm_apply_apply]
    simp only [wireTable, List.getElem?_ofFn, dif_pos edge.isLt, Option.getD_some]
    generalize W.symm (edge,0) = a
    generalize W.symm (edge,1) = b
    rcases a with ⟨ai,ap⟩
    rcases b with ⟨bi,bp⟩
    fin_cases ap <;> fin_cases bp <;>
      simp [EncodedGadgetTable.boundaryEnd,EncodedGadgetTable.boundaryVertex,
        ladderPortInv,finProdFinEquiv,Nat.add_comm]

theorem map_finRange_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem expand_eq_table {m e : ℕ} (W : ClosedFourWiring m e) :
    EncodedGadgetTable.expand m (wireTable W) =
      edgeTable (colorOrderedGraph W) expandedEdgeLabel := by
  have hw : (wireTable W).length=e := by simp [wireTable]
  unfold EncodedGadgetTable.expand
  rw [hw, ←map_finRange_val, List.map_map]
  apply List.map_congr_left
  intro edge _
  exact expandRecord_eq W edge

theorem compile_eq_word {m e : ℕ} (W : ClosedFourWiring m e) :
    EncodedGadgetTable.compile m (wireTable W) =
      encodeWord (EncodedColoredWordSemantics.graphWord (colorOrderedGraph W) expandedEdgeLabel) := by
  unfold EncodedGadgetTable.compile
  rw [expand_eq_table, compile_table]

theorem compile_length {m e : ℕ} (W : ClosedFourWiring m e) :
    (EncodedGadgetTable.compile m (wireTable W)).length = m*7+e := by
  unfold EncodedGadgetTable.compile
  rw [expand_eq_table, compile_table_length]

#print axioms internal_endpoint
#print axioms external_endpoint
#print axioms expandRecord_eq
#print axioms expand_eq_table
#print axioms compile_eq_word
#print axioms compile_length
end Color.EncodedGadgetTableSemantics
