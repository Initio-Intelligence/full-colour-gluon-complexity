import GluonHardness.EncodedColoredWord
import GluonHardness.ThreeLayerTrace

/-! Stable finite edge order, and equality of the full observable with the
existing three-layer construction. No equality of arbitrary list orders is used. -/
noncomputable section
namespace Color.EncodedColoredWordSemantics
open ThreeLayerTrace DipoleWordBounds DepolarizationMixing
open scoped BigOperators

def layer {e : ℕ} (label : Fin e → Fin 3) (j : Fin 3) : List (Fin e) :=
  (List.finRange e).filter (fun edge => decide (label edge=j))

@[simp] theorem mem_layer {e : ℕ} (label : Fin e → Fin 3) (j : Fin 3) (edge : Fin e) :
    edge ∈ layer label j ↔ label edge=j := by simp [layer]

theorem layer_nodup {e : ℕ} (label : Fin e → Fin 3) (j : Fin 3) :
    (layer label j).Nodup := (List.nodup_finRange e).filter _

theorem layer_disjoint {e : ℕ} (label : Fin e → Fin 3) (j k : Fin 3) (h : j≠k) :
    List.Disjoint (layer label j) (layer label k) := by
  rw [List.disjoint_left]
  intro edge hj hk
  exact h (((mem_layer label j edge).mp hj).symm.trans ((mem_layer label k edge).mp hk))

def edgeOrder {e : ℕ} (label : Fin e → Fin 3) : List (Fin e) :=
  (layer label 0 ++ layer label 1) ++ layer label 2

theorem edgeOrder_nodup {e : ℕ} (label : Fin e → Fin 3) : (edgeOrder label).Nodup := by
  unfold edgeOrder
  rw [List.nodup_append',List.nodup_append']
  refine ⟨⟨layer_nodup _ _,layer_nodup _ _,layer_disjoint _ _ _ (by decide)⟩,
    layer_nodup _ _,?_⟩
  rw [List.disjoint_append_left]
  exact ⟨layer_disjoint _ _ _ (by decide),layer_disjoint _ _ _ (by decide)⟩

theorem mem_edgeOrder {e : ℕ} (label : Fin e → Fin 3) (edge : Fin e) : edge ∈ edgeOrder label := by
  have h : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
  rcases h (label edge) with h | h | h <;> simp [edgeOrder,h]

theorem layer_filter_incident {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) (hlabel : ∀ x p,label (g.incidence (x,p)).1=p)
    (x : Fin v) (j : Fin 3) :
    (layer label j).filter (fun edge => decide (ColoredEdgeOrder.Incident g x edge)) =
      [(g.incidence (x,j)).1] := by
  apply List.perm_singleton.mp
  apply (List.perm_ext_iff_of_nodup ((layer_nodup label j).filter _) (by simp)).mpr
  intro edge
  simp only [List.mem_filter,mem_layer,decide_eq_true_eq,List.mem_singleton]
  constructor
  · rintro ⟨hj,hi⟩
    exact ColoredEdgeOrder.incident_with_label g label hlabel x edge j hj hi
  · intro h
    subst edge
    exact ⟨hlabel x j,⟨j,rfl⟩⟩

theorem edgeOrder_filter_incident {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) (hlabel : ∀ x p,label (g.incidence (x,p)).1=p) (x : Fin v) :
    (edgeOrder label).filter (fun edge => decide (ColoredEdgeOrder.Incident g x edge)) =
      [(g.incidence (x,0)).1,(g.incidence (x,1)).1,(g.incidence (x,2)).1] := by
  simp only [edgeOrder,List.filter_append,layer_filter_incident g label hlabel x]
  rfl

def graphWord {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e) (label : Fin e → Fin 3) :
    List (Fin v × Fin v) := (edgeOrder label).map (edgeEnds g)

theorem word_edge_expansion {r : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (ends : α → Fin r × Fin r) (edges : List α) (hn : edges.Nodup)
    (hc : ∀ edge : α,edge ∈ edges) :
    wordObservable (edges.map ends) =
      ∑ choice : α → TermChoice, tensorProduct (fixedLocalWord ends choice edges) := by
  rw [wordObservable_expansion]
  simp_rw [orientedWord_tensor]
  rw [← (positionChoicesEquiv ends edges hn hc).sum_comp (fun t =>
    tensorProduct (orientedLocalWord (edges.map ends) t))]
  simp_rw [positionChoicesEquiv_apply,localWord_positionChoices]

theorem fixedLocalWord_eq {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) (hlabel : ∀ x p,label (g.incidence (x,p)).1=p)
    (choice : Fin e → TermChoice) (x : Fin v) :
    fixedLocalWord (edgeEnds g) choice (edgeOrder label) x =
      fixedLocalWord (edgeEnds g) choice (ColoredEdgeOrder.edgeOrder label) x := by
  unfold fixedLocalWord
  have hf (edges : List (Fin e)) := foldr_filter_of_skip
    (fun edge O => siteStep (edgeEnds g edge) (choice edge) x O)
    (fun edge => decide (ColoredEdgeOrder.Incident g x edge))
    (fun edge he O => siteStep_skip g x edge (of_decide_eq_false he) (choice edge) O)
    (1 : LocalMatrix) edges
  rw [hf (edgeOrder label),hf (ColoredEdgeOrder.edgeOrder label),
    edgeOrder_filter_incident g label hlabel x,ColoredEdgeOrder.edgeOrder_filter_incident g label hlabel x]

theorem graphWord_observable_eq {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) (hlabel : ∀ x p,label (g.incidence (x,p)).1=p) :
    wordObservable (graphWord g label)=wordObservable (ThreeLayerTrace.graphWord g label) := by
  rw [graphWord,ThreeLayerTrace.graphWord,
    word_edge_expansion (edgeEnds g) _ (edgeOrder_nodup label) (mem_edgeOrder label),
    word_edge_expansion (edgeEnds g) _ (ColoredEdgeOrder.edgeOrder_nodup label) (ColoredEdgeOrder.mem_edgeOrder label)]
  apply Finset.sum_congr rfl
  intro choice _
  congr 1
  funext x
  exact fixedLocalWord_eq g label hlabel choice x

theorem edgeOrder_length {e : ℕ} (label : Fin e → Fin 3) : (edgeOrder label).length=e := by
  have hp : (edgeOrder label).Perm (List.finRange e) := by
    apply (List.perm_ext_iff_of_nodup (edgeOrder_nodup label) (List.nodup_finRange e)).mpr
    intro a
    simp [mem_edgeOrder]
  simpa using hp.length_eq

def encodeWord {v : ℕ} (w : List (Fin v × Fin v)) : List (Nat × Nat) :=
  w.map (fun ij => (ij.1.val,ij.2.val))

def edgeTable {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e) (label : Fin e → Fin 3) :
    List EncodedColoredWord.Edge :=
  (List.finRange e).map (fun edge =>
    ((label edge).val,((edgeEnds g edge).1.val,(edgeEnds g edge).2.val)))

theorem layer_table {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) (j : Fin 3) (edges : List (Fin e)) :
    EncodedColoredWord.layer (edges.map (fun edge =>
      ((label edge).val,((edgeEnds g edge).1.val,(edgeEnds g edge).2.val)))) j.val =
    ((edges.filter (fun edge => decide (label edge=j))).map (edgeEnds g)).map
      (fun ij => (ij.1.val,ij.2.val)) := by
  induction edges with
  | nil => rfl
  | cons edge edges ih =>
    by_cases h : label edge=j
    · simp [EncodedColoredWord.layer,h] at ih ⊢
      exact ih
    · have hv : (label edge).val≠j.val := fun hh => h (Fin.ext hh)
      simp [EncodedColoredWord.layer,h,hv] at ih ⊢
      exact ih

theorem compile_table {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) :
    EncodedColoredWord.compile (edgeTable g label)=encodeWord (graphWord g label) := by
  unfold EncodedColoredWord.compile edgeTable encodeWord graphWord edgeOrder layer
  have h0 := layer_table g label (0 : Fin 3) (List.finRange e)
  have h1 := layer_table g label (1 : Fin 3) (List.finRange e)
  have h2 := layer_table g label (2 : Fin 3) (List.finRange e)
  norm_num at h0 h1 h2
  rw [h0,h1,h2]
  simp only [List.map_append,List.map_map]

theorem compile_table_length {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) : (EncodedColoredWord.compile (edgeTable g label)).length=e := by
  rw [compile_table]
  simp only [encodeWord,graphWord,List.length_map,edgeOrder_length]

theorem graphWord_trace {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) (hlabel : ∀ x p,label (g.incidence (x,p)).1=p) :
    Matrix.trace (wordObservable (graphWord g label))=
      (3 : ℂ)^v*(2 : ℂ)^(v/2)*(ClosedColorGraph.fEvaluation g : ℂ) := by
  rw [graphWord_observable_eq g label hlabel,ThreeLayerTrace.graphWord_trace g label hlabel]

def queryWord {m e : ℕ} (W : ClosedFourWiring m e) (n : ℕ) :=
  graphWord (EdgeColoredGadget.colorOrderedQueryGraph W n) EdgeColoredGadget.expandedEdgeLabel

theorem queryWord_observable_eq {m e : ℕ} (W : ClosedFourWiring m e) (n : ℕ) :
    wordObservable (queryWord W n)=wordObservable (ThreeLayerTrace.queryWord W n) :=
  graphWord_observable_eq _ _
    (EdgeColoredGadget.colorOrderedGraph_port_labels (ChainGadget.chainWiring W n))

theorem queryWord_length {m e : ℕ} (W : ClosedFourWiring m e) (n : ℕ) :
    (queryWord W n).length=(m*(n+1))*7+(m*(n*2)+e) := by
  simp only [queryWord,graphWord,List.length_map,edgeOrder_length]

#print axioms edgeOrder_filter_incident
#print axioms word_edge_expansion
#print axioms graphWord_observable_eq
#print axioms compile_table
#print axioms compile_table_length
#print axioms graphWord_trace
#print axioms queryWord_observable_eq
#print axioms queryWord_length
end Color.EncodedColoredWordSemantics
