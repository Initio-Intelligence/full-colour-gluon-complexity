import GluonHardness.SATIncidenceRibbonRestriction
import GluonHardness.DrawingSourceSubdivision
import Complexity.Logics.Propositional.CNF.Occurrence

/-! Literal occurrence positions are in bijection with the original SAT graph's
edge records, including repeated literals and repeated parallel incidences. -/
noncomputable section
namespace SourceCountingReduction.SATIncidenceRibbon
open Cslib.Logic.PL Cslib.Complexity ClauseRibbon

variable (φ : CNF Nat) (hφ : ∀c∈φ,c.length=3)

def occurrenceAt (o : Fin φ.length × Fin 3) : Cslib.Logic.PL.Occurrence Nat :=
  (o.1.val,o.2.val,sourceLiterals φ o.1 o.2)

include hφ in
theorem occurrenceAt_mem (o : Fin φ.length × Fin 3) : occurrenceAt φ o∈Cslib.Logic.PL.occurrences φ := by
  apply mem_occurrences.mpr
  have hc := hφ φ[o.1.val] (List.getElem_mem o.1.isLt)
  have hp : o.2.val<φ[o.1.val].length := by rw [hc]; exact o.2.isLt
  refine ⟨o.1.isLt,hp,?_⟩
  exact List.getD_eq_getElem _ _ hp

def occurrencePositionEquiv : (Fin φ.length × Fin 3) ≃ {o // o∈Cslib.Logic.PL.occurrences φ} where
  toFun o := ⟨occurrenceAt φ o,occurrenceAt_mem φ hφ o⟩
  invFun o :=
    let hc := (mem_occurrences.mp o.property)
    (⟨o.val.1,hc.choose⟩,⟨o.val.2.1,by
      have hh := hφ (φ[o.val.1]'hc.choose) (List.getElem_mem hc.choose)
      have hp := hc.choose_spec.choose
      omega⟩)
  left_inv o := rfl
  right_inv o := by
    apply Subtype.ext
    rcases o with ⟨⟨c,p,l⟩,ho⟩
    obtain ⟨hc,hp,hl⟩ := mem_occurrences.mp ho
    change (c,p,(φ[c]).getD p (0,false))=(c,p,l)
    rw [List.getD_eq_getElem _ _ hp,←hl]

def occurrenceIndex : (Fin φ.length × Fin 3) ≃ Fin (Cslib.Logic.PL.occurrences φ).length :=
  (occurrencePositionEquiv φ hφ).trans ((occurrences_nodup φ).getEquiv _).symm

theorem occurrenceIndex_lookup (o : Fin φ.length × Fin 3) :
    (Cslib.Logic.PL.occurrences φ).get (occurrenceIndex φ hφ o)=occurrenceAt φ o := by
  exact congrArg Subtype.val (((occurrences_nodup φ).getEquiv _).apply_symm_apply
    (occurrencePositionEquiv φ hφ o))

def sourceEdgeEquiv : (Fin φ.length × Fin 3) ≃ Fin (SAT.incidenceGraph φ).2.length :=
  (occurrenceIndex φ hφ).trans (finCongr (by simp [SAT.incidenceGraph]))

theorem sourceEdge_lookup (o : Fin φ.length × Fin 3) :
    (SAT.incidenceGraph φ).2.get (sourceEdgeEquiv φ hφ o)=
      (φ.distinctVars.idxOf (sourceLiterals φ o.1 o.2).1,φ.distinctVars.length+o.1.val) := by
  change ((Cslib.Logic.PL.occurrences φ).map _)[(occurrenceIndex φ hφ o).val]=_
  rw [List.getElem_map]
  change (φ.distinctVars.idxOf ((Cslib.Logic.PL.occurrences φ).get (occurrenceIndex φ hφ o)).2.2.1,
    φ.distinctVars.length+((Cslib.Logic.PL.occurrences φ).get (occurrenceIndex φ hφ o)).1)=_
  rw [occurrenceIndex_lookup]
  rfl

include hφ in
theorem sourceVariable_mem (o : Fin φ.length × Fin 3) :
    (sourceLiterals φ o.1 o.2).1∈φ.distinctVars :=
  CNF.mem_distinctVars.mpr (variable_mem_of_mem_occurrences (occurrenceAt_mem φ hφ o))

theorem range_idxOf (N x : Nat) (hx : x<N) : (List.range N).idxOf x=x := by
  have hi := List.idxOf_lt_length_of_mem (List.mem_range.mpr hx)
  simpa only [List.getElem_range] using (List.getElem_idxOf hi)

theorem sourceGraph_left {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph φ) d)
    (o : Fin φ.length × Fin 3) :
    ((DrawingSourceSubdivision.sourceGraph hd).left (sourceEdgeEquiv φ hφ o)).val=
      φ.distinctVars.length+o.1.val := by
  change (List.range (φ.distinctVars.length+φ.length)).idxOf
    ((SAT.incidenceGraph φ).2.get (sourceEdgeEquiv φ hφ o)).2=_
  rw [sourceEdge_lookup,range_idxOf]
  omega

theorem sourceGraph_right {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph φ) d)
    (o : Fin φ.length × Fin 3) :
    ((DrawingSourceSubdivision.sourceGraph hd).right (sourceEdgeEquiv φ hφ o)).val=
      φ.distinctVars.idxOf (sourceLiterals φ o.1 o.2).1 := by
  change (List.range (φ.distinctVars.length+φ.length)).idxOf
    ((SAT.incidenceGraph φ).2.get (sourceEdgeEquiv φ hφ o)).1=_
  rw [sourceEdge_lookup,range_idxOf]
  have := List.idxOf_lt_length_of_mem (sourceVariable_mem φ hφ o)
  omega

#print axioms sourceEdge_lookup
#print axioms sourceGraph_left
#print axioms sourceGraph_right
end SourceCountingReduction.SATIncidenceRibbon
