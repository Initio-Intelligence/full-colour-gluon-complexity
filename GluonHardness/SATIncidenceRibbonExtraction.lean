import GluonHardness.SATIncidenceRibbonEnumeration

/-! Recover the variable and clause permutations from the actual incidence
GraphRibbon. The drawing source graph runs clause-to-variable, so the dart
enumeration explicitly reverses each edge. -/
noncomputable section
namespace SourceCountingReduction.SATIncidenceRibbon
open Cslib.Logic.PL Cslib.Complexity ClauseRibbon CoalitionRibbonSplice
open VariableSubdivision SubdivisionInterpolation Color.MedialNetwork Color.RibbonEuler
open CombinatorialMap.EdgeInsertion

variable (φ : CNF Nat) (hφ : ∀c∈φ,c.length=3)
  {d : Graph.OrthogonalDrawing} (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph φ) d)
  (R : GraphRibbon (DrawingSourceSubdivision.sourceGraph hd))

def sourceDartEquiv : ((Fin φ.length × Fin 3) × Fin 2) ≃ Dart (SAT.incidenceGraph φ).2.length :=
  Equiv.prodCongr (sourceEdgeEquiv φ hφ) (Equiv.swap 0 1)

def extractedRotation : Equiv.Perm ((Fin φ.length × Fin 3) × Fin 2) :=
  ((sourceDartEquiv φ hφ).trans R.rotation).trans (sourceDartEquiv φ hφ).symm

def extractedLabel (a : (Fin φ.length × Fin 3) × Fin 2) : Fin (SAT.incidenceGraph φ).1.length :=
  R.label (sourceDartEquiv φ hφ a)

theorem extracted_commutes (a : (Fin φ.length × Fin 3) × Fin 2) :
    sourceDartEquiv φ hφ (extractedRotation φ hφ hd R a)=R.rotation (sourceDartEquiv φ hφ a) := by
  simp [extractedRotation]

theorem extracted_sameCycle (a b : (Fin φ.length × Fin 3) × Fin 2) :
    (extractedRotation φ hφ hd R).SameCycle a b ↔ extractedLabel φ hφ hd R a=extractedLabel φ hφ hd R b := by
  rw [sameCycle_transport (sourceDartEquiv φ hφ) _ R.rotation (extracted_commutes φ hφ hd R),R.sameCycle]
  rfl

theorem label_zero (o : Fin φ.length × Fin 3) :
    (extractedLabel φ hφ hd R (o,0)).val=φ.distinctVars.idxOf (sourceLiterals φ o.1 o.2).1 := by
  change (R.label (sourceEdgeEquiv φ hφ o,1)).val=_
  rw [R.right,sourceGraph_right]

theorem label_one (o : Fin φ.length × Fin 3) :
    (extractedLabel φ hφ hd R (o,1)).val=φ.distinctVars.length+o.1.val := by
  change (R.label (sourceEdgeEquiv φ hφ o,0)).val=_
  rw [R.left,sourceGraph_left]

theorem label_side (a : (Fin φ.length × Fin 3) × Fin 2) :
    (extractedLabel φ hφ hd R a).val<φ.distinctVars.length ↔ a.2=0 := by
  rcases a with ⟨o,s⟩
  have hs : s=0 ∨ s=1 := by omega
  rcases hs with rfl|rfl
  · rw [label_zero]
    exact iff_of_true (List.idxOf_lt_length_of_mem (sourceVariable_mem φ hφ o)) rfl
  · rw [label_one]
    constructor
    · intro h; omega
    · intro h; exact False.elim ((by decide : (1 : Fin 2)≠0) h)

theorem extracted_preserves_side (a : (Fin φ.length × Fin 3) × Fin 2) :
    (extractedRotation φ hφ hd R a).2=a.2 := by
  have hl := (extracted_sameCycle φ hφ hd R _ _).mp
    ((Equiv.Perm.SameCycle.refl (extractedRotation φ hφ hd R) a).apply_left)
  have hh : ((extractedRotation φ hφ hd R a).2=0 ↔ a.2=0) := by
    rw [←label_side φ hφ hd R,←label_side φ hφ hd R,hl]
  omega

def variableOrder : Equiv.Perm (Fin φ.length × Fin 3) :=
  restrictSnd (extractedRotation φ hφ hd R) (extracted_preserves_side φ hφ hd R) 0

def clauseOrder : Equiv.Perm (Fin φ.length × Fin 3) :=
  restrictSnd (extractedRotation φ hφ hd R) (extracted_preserves_side φ hφ hd R) 1

theorem variable_sameCycle (o p : Fin φ.length × Fin 3) :
    (variableOrder φ hφ hd R).SameCycle o p ↔
      (sourceLiterals φ o.1 o.2).1=(sourceLiterals φ p.1 p.2).1 := by
  rw [variableOrder,restrictSnd_sameCycle,extracted_sameCycle,Fin.ext_iff,label_zero,label_zero]
  exact List.idxOf_inj (sourceVariable_mem φ hφ o)

theorem variable_preserves (o : Fin φ.length × Fin 3) :
    (sourceLiterals φ (variableOrder φ hφ hd R o).1 (variableOrder φ hφ hd R o).2).1=
      (sourceLiterals φ o.1 o.2).1 :=
  (variable_sameCycle φ hφ hd R _ _).mp ((Equiv.Perm.SameCycle.refl _ o).apply_left)

theorem clause_sameCycle (o p : Fin φ.length × Fin 3) :
    (clauseOrder φ hφ hd R).SameCycle o p ↔ o.1=p.1 := by
  rw [clauseOrder,restrictSnd_sameCycle,extracted_sameCycle,Fin.ext_iff,label_one,label_one]
  simp only [Nat.add_left_cancel_iff,Fin.val_inj]

theorem clause_preserves (o : Fin φ.length × Fin 3) :
    (clauseOrder φ hφ hd R o).1=o.1 :=
  (clause_sameCycle φ hφ hd R _ _).mp ((Equiv.Perm.SameCycle.refl _ o).apply_left)

theorem extracted_incidence :
    incidenceRotation (variableOrder φ hφ hd R) (clauseOrder φ hφ hd R)=extractedRotation φ hφ hd R :=
  incidence_eq _ (extracted_preserves_side φ hφ hd R)

theorem sourceDart_flip (a : (Fin φ.length × Fin 3) × Fin 2) :
    sourceDartEquiv φ hφ (ClauseRibbon.flip a)=edgeSwitch (fun _=>true) (sourceDartEquiv φ hφ a) := by
  rcases a with ⟨o,s⟩
  fin_cases s <;> rfl

theorem sourceDart_face (a : (Fin φ.length × Fin 3) × Fin 2) :
    sourceDartEquiv φ hφ (face (variableOrder φ hφ hd R) (clauseOrder φ hφ hd R) a)=
      boundaryPermutation R.rotation (selected Finset.univ) (sourceDartEquiv φ hφ a) := by
  have hinv (x : (Fin φ.length × Fin 3) × Fin 2) :
      sourceDartEquiv φ hφ ((extractedRotation φ hφ hd R).symm x)=
        R.rotation.symm (sourceDartEquiv φ hφ x) := by
    apply R.rotation.injective
    rw [←extracted_commutes,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  change sourceDartEquiv φ hφ
    ((incidenceRotation (variableOrder φ hφ hd R) (clauseOrder φ hφ hd R)).symm (ClauseRibbon.flip a))=_
  rw [extracted_incidence,hinv,sourceDart_flip]
  change _=R.rotation.symm (edgeSwitch (selected Finset.univ) _)
  rw [edgeSwitch_full]

theorem source_euler :
    (orbitCount (incidenceRotation (variableOrder φ hφ hd R) (clauseOrder φ hφ hd R)) : Int)-
      Fintype.card (Fin φ.length × Fin 3)+
      orbitCount (face (variableOrder φ hφ hd R) (clauseOrder φ hφ hd R))=
      2*Fintype.card (PairComponents
        (incidenceRotation (variableOrder φ hφ hd R) (clauseOrder φ hφ hd R)) ClauseRibbon.flip) := by
  have hrot (a) : sourceDartEquiv φ hφ
      (incidenceRotation (variableOrder φ hφ hd R) (clauseOrder φ hφ hd R) a)=
        R.rotation (sourceDartEquiv φ hφ a) := by rw [extracted_incidence,extracted_commutes]
  have hv := Fintype.card_congr (cycleTransport (sourceDartEquiv φ hφ) _ _ hrot)
  have hf := Fintype.card_congr (cycleTransport (sourceDartEquiv φ hφ) _ _ (sourceDart_face φ hφ hd R))
  have hc := Fintype.card_congr ((pairTransport (sourceDartEquiv φ hφ) _ ClauseRibbon.flip
    R.rotation (edgeSwitch (fun _=>true)) hrot (sourceDart_flip φ hφ)).trans (standardComponents R.rotation))
  have he := Fintype.card_congr (sourceEdgeEquiv φ hφ)
  simp only [Fintype.card_fin] at he
  change orbitCount (incidenceRotation (variableOrder φ hφ hd R) (clauseOrder φ hφ hd R))=
    vertexCycleCount R.rotation at hv
  change orbitCount (face (variableOrder φ hφ hd R) (clauseOrder φ hφ hd R))=
    boundaryCycleCount R.rotation (selected Finset.univ) at hf
  rw [hv,hf,hc,he]
  exact R.euler

#print axioms variable_sameCycle
#print axioms source_euler
end SourceCountingReduction.SATIncidenceRibbon
