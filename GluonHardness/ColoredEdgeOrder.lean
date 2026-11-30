import GluonHardness.ColoredMatching
import Mathlib.Data.List.NodupEquivFin

noncomputable section
namespace Color.ColoredEdgeOrder

def layer {e : ℕ} (label : Fin e → Fin 3) (j : Fin 3) : List (Fin e) :=
  (Finset.univ.filter fun edge => label edge = j).toList

@[simp] theorem mem_layer {e : ℕ} (label : Fin e → Fin 3) (j : Fin 3) (edge : Fin e) :
    edge ∈ layer label j ↔ label edge = j := by simp [layer]

theorem layer_nodup {e : ℕ} (label : Fin e → Fin 3) (j : Fin 3) :
    (layer label j).Nodup := Finset.nodup_toList _

theorem layer_disjoint {e : ℕ} (label : Fin e → Fin 3) (j k : Fin 3) (h : j ≠ k) :
    List.Disjoint (layer label j) (layer label k) := by
  rw [List.disjoint_left]
  intro edge hj hk
  exact h ((mem_layer label j edge).mp hj |>.symm.trans ((mem_layer label k edge).mp hk))

def edgeOrder {e : ℕ} (label : Fin e → Fin 3) : List (Fin e) :=
  (layer label 0 ++ layer label 1) ++ layer label 2

theorem edgeOrder_nodup {e : ℕ} (label : Fin e → Fin 3) : (edgeOrder label).Nodup := by
  unfold edgeOrder
  rw [List.nodup_append', List.nodup_append']
  refine ⟨⟨layer_nodup _ _, layer_nodup _ _, layer_disjoint _ _ _ (by decide)⟩,
    layer_nodup _ _, ?_⟩
  rw [List.disjoint_append_left]
  exact ⟨layer_disjoint _ _ _ (by decide), layer_disjoint _ _ _ (by decide)⟩

theorem mem_edgeOrder {e : ℕ} (label : Fin e → Fin 3) (edge : Fin e) :
    edge ∈ edgeOrder label := by
  have h : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases h (label edge) with h | h | h <;> simp [edgeOrder, h]

def edgeEnumeration {e : ℕ} (label : Fin e → Fin 3) :
    Fin (edgeOrder label).length ≃ Fin e :=
  List.Nodup.getEquivOfForallMemList (edgeOrder label) (edgeOrder_nodup label) (mem_edgeOrder label)

theorem edgeOrder_length {e : ℕ} (label : Fin e → Fin 3) :
    (edgeOrder label).length = e := by
  simpa using Fintype.card_congr (edgeEnumeration label)

def Incident {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e) (x : Fin v) (edge : Fin e) : Prop :=
  ∃ p : Fin 3, (g.incidence (x,p)).1 = edge

instance {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e) (x : Fin v) (edge : Fin e) :
    Decidable (Incident g x edge) := Classical.propDecidable _

theorem incident_with_label {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) (hlabel : ∀ x p, label (g.incidence (x,p)).1 = p)
    (x : Fin v) (edge : Fin e) (j : Fin 3) (hj : label edge = j) (hi : Incident g x edge) :
    edge = (g.incidence (x,j)).1 := by
  obtain ⟨p,hp⟩ := hi
  have h := hlabel x p
  rw [hp, hj] at h
  subst p
  exact hp.symm

theorem layer_filter_incident {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) (hlabel : ∀ x p, label (g.incidence (x,p)).1 = p)
    (x : Fin v) (j : Fin 3) :
    (layer label j).filter (fun edge => decide (Incident g x edge)) = [(g.incidence (x,j)).1] := by
  apply List.perm_singleton.mp
  apply (List.perm_ext_iff_of_nodup ((layer_nodup label j).filter _) (by simp)).mpr
  intro edge
  simp only [List.mem_filter, mem_layer, decide_eq_true_eq, List.mem_singleton]
  constructor
  · rintro ⟨hj,hi⟩
    exact incident_with_label g label hlabel x edge j hj hi
  · intro h
    subst edge
    exact ⟨hlabel x j, ⟨j,rfl⟩⟩

/-- Every vertex sees exactly its port-0, port-1, port-2 edges in that order. -/
theorem edgeOrder_filter_incident {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) (hlabel : ∀ x p, label (g.incidence (x,p)).1 = p) (x : Fin v) :
    (edgeOrder label).filter (fun edge => decide (Incident g x edge)) =
      [(g.incidence (x,0)).1, (g.incidence (x,1)).1, (g.incidence (x,2)).1] := by
  simp only [edgeOrder, List.filter_append, layer_filter_incident g label hlabel x]
  rfl

#print axioms edgeOrder_nodup
#print axioms edgeEnumeration
#print axioms edgeOrder_length
#print axioms edgeOrder_filter_incident
end Color.ColoredEdgeOrder
