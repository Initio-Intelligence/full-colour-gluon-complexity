import GluonHardness.SATIncidenceRibbonSource
import GluonHardness.CubicRibbonIncidenceRegularizer
import GluonHardness.CNFOrderedCubic

/-! Unconditional semantic SAT-to-certified-planar-cubic source construction.
The graph is the literal existing supplied-order compiler followed by the
literal deficit compiler. Its drawing-derived order is still noncomputable
here; no machine runtime theorem or full physical hardness theorem is claimed. -/
noncomputable section
namespace SourceCountingReduction.SATPlanarCubicSource
open Cslib.Logic.PL CNFIndependentGraph CNFIndependentIncidence VariableSubdivision
open CubicRegularizerRibbon ISRegularizerSemantics
attribute [local irreducible] SATIncidenceRibbon.actualCompilerOutput SATIncidenceRibbon.actualVariableTable
attribute [local irreducible] SourceCountingReduction.compile ExactOneToOrdinarySAT.compile
  EncodedCNFIndependent.occurrences EncodedOrderedCNF.graph EncodedISRegularizer.graph EncodedISRegularizer.deficits

def literalRibbon (os : List EncodedCNFIndependent.Occurrence) (table : List Nat)
    (ν : Equiv.Perm (Fin os.length)) (hn : ∀i,table.getD i.val 0=(ν i).val)
    (hv : Valid (3*os.length) (EncodedOrderedCNF.graph os table))
    (R : GraphRibbon (CNFOrderedRibbonCompiler.compilerGraph os table ν hn)) :
    GraphRibbon (listedGraph (3*os.length) (EncodedOrderedCNF.graph os table) hv) :=
  GraphRibbonTransport.transportEdges R (finCongr (Nat.mul_comm _ _)) (Equiv.refl _) (fun _=>false)
    (fun i=>by apply Fin.ext; rfl) (fun i=>by apply Fin.ext; rfl)

def certificate (φ : CNF Nat) :
    CNFOrderedSemantics.Certificate (ExactOneToOrdinarySAT.fromSAT φ)
      (SATIncidenceRibbon.actualVariableTable φ) :=
  (SATIncidenceRibbon.actualCompilerOutput φ).1

def fromSAT (φ : CNF Nat) : EncodedISRegularizer.Input :=
  CNFOrderedCubic.compile (ExactOneToOrdinarySAT.fromSAT φ,SATIncidenceRibbon.actualVariableTable φ)

theorem correct (φ : CNF Nat) :
    (∃s : Nat → Bool,EdgeIndependent (fromSAT φ).2.1 s ∧
      (fromSAT φ).2.2≤selectedCount (fromSAT φ).1 s) ↔ φ.Satisfiable :=
  (CNFOrderedCubic.correct (certificate φ)).trans (ExactOneToOrdinarySAT.fromSAT_satisfiable φ)

theorem clause_size (φ : CNF Nat) : ∀c∈ExactOneToOrdinarySAT.fromSAT φ,c.length≤3 := by
  intro c hc
  rcases ExactOneToOrdinarySAT.output_clause_length (SourceCountingReduction.compile φ).1
    (SATIncidenceRibbon.actualSource_lengths φ) c hc with he|he <;> omega

theorem valid (φ : CNF Nat) : Valid (fromSAT φ).1 (fromSAT φ).2.1 :=
  CNFOrderedCubic.edges_valid (certificate φ)

theorem cubic (φ : CNF Nat) (v : Fin (fromSAT φ).1) : degree (fromSAT φ).2.1 v.val=3 :=
  CNFOrderedCubic.cubic (certificate φ) (clause_size φ) v

def baseRibbon (φ : CNF Nat) :
    GraphRibbon (listedGraph
      (EncodedOrderedCNF.compile (ExactOneToOrdinarySAT.fromSAT φ,SATIncidenceRibbon.actualVariableTable φ)).1
      (EncodedOrderedCNF.compile (ExactOneToOrdinarySAT.fromSAT φ,SATIncidenceRibbon.actualVariableTable φ)).2.1
      (CNFOrderedDegree.edge_valid (certificate φ))) :=
  literalRibbon _ _ (certificate φ).next (certificate φ).lookup
    (CNFOrderedDegree.edge_valid (certificate φ)) (SATIncidenceRibbon.actualCompilerOutput φ).2

def ribbon (φ : CNF Nat) : GraphRibbon (listedGraph (fromSAT φ).1 (fromSAT φ).2.1 (valid φ)) :=
  regularizedRibbon _ _ (CNFOrderedDegree.edge_valid (certificate φ)) (baseRibbon φ)

def incidence (φ : CNF Nat) : CoalitionRibbonSplice.Incidence (fromSAT φ).1 (fromSAT φ).2.1.length :=
  cubicIncidence _ _ (valid φ) (ribbon φ) (cubic φ)

theorem genus_zero (φ : CNF Nat) : CoalitionSubdivision.SourceGenusZero (incidence φ) :=
  cubicIncidence_genus_zero _ _ (valid φ) (ribbon φ) (cubic φ)

theorem incidence_left (φ : CNF Nat) (i : Fin (fromSAT φ).2.1.length) :
    ((incidence φ (i,0)).1).val=((fromSAT φ).2.1.get i).1 :=
  cubicIncidence_left _ _ (valid φ) (ribbon φ) (cubic φ) i

theorem incidence_right (φ : CNF Nat) (i : Fin (fromSAT φ).2.1.length) :
    ((incidence φ (i,1)).1).val=((fromSAT φ).2.1.get i).2 :=
  cubicIncidence_right _ _ (valid φ) (ribbon φ) (cubic φ) i

#print axioms correct
#print axioms ribbon
#print axioms incidence
#print axioms genus_zero
end SourceCountingReduction.SATPlanarCubicSource
