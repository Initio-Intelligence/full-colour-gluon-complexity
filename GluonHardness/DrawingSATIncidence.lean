import GluonHardness.DrawingSourceRibbon
import GluonHardness.SourcePlanarOneInThree

/-! Discharge the no-isolated-vertex boundary for actual nonempty-clause SAT
incidence graphs. The empty formula is included: it has no declared vertices. -/
noncomputable section
namespace SourceCountingReduction.DrawingSATIncidence
open Cslib.Complexity Cslib.Logic.PL VariableSubdivision DrawingSourceSubdivision

theorem source_incident {G : Graph} {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hi : ∀v∈G.1,∃a∈G.2,v=a.1 ∨ v=a.2) :
    Function.Surjective (Suppression.sourceLabel (sourceGraph hd)) := by
  intro v
  obtain ⟨a,ha,hv⟩ := hi G.1[v.val] (List.getElem_mem v.isLt)
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
  rcases hv with hv|hv
  · refine ⟨(⟨i,hi⟩,1),?_⟩
    apply Fin.ext
    change G.1.idxOf G.2[i].1=v.val
    rw [←hv]
    exact hd.labelsNodup.idxOf_getElem v.val v.isLt
  · refine ⟨(⟨i,hi⟩,0),?_⟩
    apply Fin.ext
    change G.1.idxOf G.2[i].2=v.val
    rw [←hv]
    exact hd.labelsNodup.idxOf_getElem v.val v.isLt

theorem incidence_no_isolated (φ : CNF Nat) (hφ : ∀c∈φ,0<c.length) :
    ∀v∈(SAT.incidenceGraph φ).1,∃a∈(SAT.incidenceGraph φ).2,v=a.1 ∨ v=a.2 := by
  intro v hv
  have hv' : v<φ.distinctVars.length+φ.length := List.mem_range.mp hv
  by_cases hvar : v<φ.distinctVars.length
  · have hm : φ.distinctVars[v]∈φ.vars := CNF.mem_distinctVars.mp (List.getElem_mem hvar)
    rw [←map_occurrences] at hm
    obtain ⟨o,ho,he⟩ := List.mem_map.mp hm
    refine ⟨(φ.distinctVars.idxOf o.2.2.1,φ.distinctVars.length+o.1),
      List.mem_map.mpr ⟨o,ho,rfl⟩,Or.inl ?_⟩
    rw [he]
    exact (φ.nodup_distinctVars.idxOf_getElem v hvar).symm
  · have hc : v-φ.distinctVars.length<φ.length := by omega
    have hl : 0<φ[v-φ.distinctVars.length].length := hφ _ (List.getElem_mem hc)
    let o : Occurrence Nat := (v-φ.distinctVars.length,0,φ[v-φ.distinctVars.length][0])
    have ho : o∈occurrences φ := mem_occurrences.mpr ⟨hc,hl,rfl⟩
    refine ⟨(φ.distinctVars.idxOf o.2.2.1,φ.distinctVars.length+o.1),
      List.mem_map.mpr ⟨o,ho,rfl⟩,Or.inr ?_⟩
    dsimp [o]
    omega

def ribbon (φ : CNF Nat) (hφ : ∀c∈φ,0<c.length)
    {d : Graph.OrthogonalDrawing} {w h : Nat}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph φ) d)
    (hf : Graph.drawingFits d (w+1) (h+1)) :
    GraphRibbon (sourceGraph hd) :=
  DrawingSourceRibbon.ribbon hd hf (source_incident hd (incidence_no_isolated φ hφ))

def compiledBound (φ : CNF Nat) : Nat :=
  14516280000*((toSharpThreeSAT φ).length+(toSharpThreeSAT φ).vars.length+1)

theorem compiled_fits (φ : CNF Nat) :
    Graph.drawingFits (SourceCountingReduction.compile φ).2 (compiledBound φ+1) (compiledBound φ+1) :=
  Graph.drawingFits_mono (toDrawnPlanarPositiveOneInExactThreeSATThree_fits (toSharpThreeSAT φ))
    (Nat.le_succ _) (Nat.le_succ _)

/-- The actual emitted SAT-source drawing now supplies an unconditional ribbon
of its literal incidence graph. Runtime of the drawing-derived rotation table
is a separate executable obligation. -/
def compiledRibbon (φ : CNF Nat) : GraphRibbon (sourceGraph (drawing_compile φ)) :=
  ribbon (SourceCountingReduction.compile φ).1
    (fun c hc=>by rw [((syntax_compile φ).1 c hc).1]; decide)
    (drawing_compile φ) (compiled_fits φ)

#print axioms source_incident
#print axioms incidence_no_isolated
#print axioms ribbon
#print axioms compiledRibbon
end SourceCountingReduction.DrawingSATIncidence
