import GluonHardness.CoalitionGlobalScore
import GluonHardness.CoalitionFixedPalette

/-! Independent-set soundness for compatible maximum-score gadget assignments.
The graph compiler and planar embedding are separate, unproved obligations. -/
namespace CoalitionLocalGadget
open scoped BigOperators

theorem selected_corner {α : Type*} [DecidableEq α] (c : Fin 7 → α)
    (hb : vertexBase c=3) (hs : c 0=c 1) (i : Fin 3) : c (corner i)=c 0 := by
  rcases vertexBase_max_alternates c hb with h | h
  · have h0 := congrFun h (0 : Fin 6)
    have h2 := congrFun h (2 : Fin 6)
    have h4 := congrFun h (4 : Fin 6)
    simp [selectedBits,ringLabel] at h0 h2 h4
    fin_cases i <;> simp_all [corner]
  · have h0 := congrFun h (0 : Fin 6)
    simp [selectedBits,ringLabel,hs] at h0

theorem independent_extraction {α : Type*} [DecidableEq α] {N M : Nat}
    (v : Fin N → Fin 7 → α) (e : Fin M → Fin 14 → α)
    (left right : Fin M → Fin N) (lp rp : Fin M → Fin 3)
    (hl : ∀ j,e j 0=v (left j) (corner (lp j)) ∧ e j 1=v (left j) (corner (nextCorner (lp j))))
    (hr : ∀ j,e j 6=v (right j) (corner (rp j)) ∧ e j 7=v (right j) (corner (nextCorner (rp j))))
    (hb : globalBase v e=3*(N : Int)+16*(M : Int)) :
    ∀ j,¬(v (left j) 0=v (left j) 1 ∧ v (right j) 0=v (right j) 1) := by
  obtain ⟨hv,he⟩ := global_max_local v e hb
  intro j h
  apply edge_obstruction (e j) (he j)
  constructor
  · rw [(hl j).1,(hl j).2,selected_corner _ (hv _) h.1,selected_corner _ (hv _) h.1]
  · rw [(hr j).1,(hr j).2,selected_corner _ (hv _) h.2,selected_corner _ (hv _) h.2]

def sourceVertices {N : Nat} (s : Fin N → Bool) : Fin N → Fin 7 → Fin 64 :=
  fun i => wheelColors64 (s i)
def sourceEdges {N M : Nat} (s : Fin N → Bool) (left right : Fin M → Fin N)
    (lp rp : Fin M → Fin 3) : Fin M → Fin 14 → Fin 64 := fun j =>
  edgeColors (wheelColors (s (left j)) (corner (lp j)))
    (wheelColors (s (left j)) (corner (nextCorner (lp j))))
    (wheelColors (s (right j)) (corner (rp j)))
    (wheelColors (s (right j)) (corner (nextCorner (rp j))))

theorem independent_witness_score {N M : Nat} (s : Fin N → Bool)
    (left right : Fin M → Fin N) (lp rp : Fin M → Fin 3)
    (hi : ∀ j,¬(s (left j)=true ∧ s (right j)=true)) (C : Int) :
    globalScore (sourceVertices s) (sourceEdges s left right lp rp) C=
      C*(3*(N : Int)+16*(M : Int))+(∑ i : Fin N,if s i then (1 : Int) else 0) := by
  have hv (i : Fin N) : vertexBase (sourceVertices s i)=3 := by
    simp only [sourceVertices,wheelColors64,vertexBase,eqWeight,Function.comp_apply,color64_eq]
    exact wheel_base (s i)
  have he (j : Fin M) : edgeScore (sourceEdges s left right lp rp j)=16 :=
    wheel_edge_score _ _ _ _ (hi j)
  have hs (i : Fin N) : eqWeight (sourceVertices s i 0) (sourceVertices s i 1)=
      if s i then (1 : Int) else 0 := by
    simp only [sourceVertices,wheelColors64,eqWeight,Function.comp_apply,color64_eq]
    exact wheel_bonus (s i)
  simp only [globalScore,globalBase,globalBonus,hv,he,hs,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

#print axioms selected_corner
#print axioms independent_extraction
#print axioms independent_witness_score
end CoalitionLocalGadget
