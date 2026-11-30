import GluonHardness.CountingWheelPartition
import GluonHardness.ActualSATCubicCounting

/-! Exact agreement of the incidence-indexed independent-set count with the
literal edge-list count used by the actual #SAT source reduction. -/
noncomputable section
namespace CountingIncidenceSource
open CountingWheelPartition SourceCountingReduction
open CNFOrderedCountingGraph CNFIndependentGraph
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable

theorem selectedCount_eq {N : Nat} (s : Fin N → Bool) :
    CubicIndependentMultiplicity.selectedCount s=CNFIndependentGraph.selectedCount N (extend s) := by
  simp [CubicIndependentMultiplicity.selectedCount,CNFIndependentGraph.selectedCount,
    Fintype.card_subtype]

theorem independent_iff {N : Nat} (es : List EncodedCNFIndependent.Edge)
    (ι : (Fin es.length × Fin 2) ≃ (Fin N × Fin 3))
    (hl : ∀e,((ι (e,0)).1).val=(es.get e).1)
    (hr : ∀e,((ι (e,1)).1).val=(es.get e).2) (s : Fin N → Bool) :
    Independent ι s ↔ EdgeIndependent es (extend s) := by
  have hleft (e : Fin es.length) : extend s (es.get e).1=s (ι (e,0)).1 := by
    rw [←hl e,extend_val]
  have hright (e : Fin es.length) : extend s (es.get e).2=s (ι (e,1)).1 := by
    rw [←hr e,extend_val]
  constructor
  · intro h edge he
    obtain ⟨e,rfl⟩ := List.mem_iff_get.mp he
    simpa only [hleft,hright] using h e
  · intro h e
    simpa only [hleft,hright] using h (es.get e) (List.get_mem es e)

def setsEquiv {N : Nat} (es : List EncodedCNFIndependent.Edge)
    (ι : (Fin es.length × Fin 2) ≃ (Fin N × Fin 3))
    (hl : ∀e,((ι (e,0)).1).val=(es.get e).1)
    (hr : ∀e,((ι (e,1)).1).val=(es.get e).2) (k : Nat) :
    {s : Fin N → Bool // CubicIndependentMultiplicity.selectedCount s=k ∧ Independent ι s} ≃
      Sets N es k :=
  Equiv.subtypeEquiv (Equiv.refl _) (fun s => by
    simp only [Equiv.refl_apply,selectedCount_eq,independent_iff es ι hl hr,and_comm])

theorem count_eq {N : Nat} (es : List EncodedCNFIndependent.Edge)
    (ι : (Fin es.length × Fin 2) ≃ (Fin N × Fin 3))
    (hl : ∀e,((ι (e,0)).1).val=(es.get e).1)
    (hr : ∀e,((ι (e,1)).1).val=(es.get e).2) (k : Nat) :
    independentCount ι k=CNFOrderedCountingGraph.count N es k := by
  unfold independentCount
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (setsEquiv es ι hl hr k)

theorem fromSAT_count (φ : Cslib.Logic.PL.CNF Nat) :
    independentCount (SATPlanarCubicSource.incidence φ) (SATPlanarCubicSource.fromSAT φ).2.2=
      ActualSATCubicCounting.factor φ*Cslib.Complexity.SharpSAT φ := by
  rw [count_eq _ _ (SATPlanarCubicSource.incidence_left φ) (SATPlanarCubicSource.incidence_right φ)]
  rw [← ActualSATCubicCounting.compile_eq]
  exact ActualSATCubicCounting.count_eq φ

#print axioms count_eq
#print axioms fromSAT_count
end CountingIncidenceSource
