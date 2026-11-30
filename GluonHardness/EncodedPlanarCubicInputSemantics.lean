import GluonHardness.EncodedPlanarCubicInput
import GluonHardness.EncodedRegularizerRotationSemantics
import GluonHardness.EncodedCubicIncidenceSemantics
import GluonHardness.ActualCoalitionEvaluatorSemantics
import GluonHardness.ISRegularizerDegree

noncomputable section
namespace SourceCountingReduction.EncodedPlanarCubicInput
open Color.MedialNetwork VariableSubdivision SubdivisionInterpolation CoalitionRibbonSplice
open EncodedCNFIndependent EncodedISRegularizer ISRegularizerSemantics CNFIndependentIncidence
open CNFIndependentGraph
open CubicRegularizerRibbon EncodedRegularizerRotationSemantics EncodedCubicIncidenceSemantics
open scoped BigOperators

variable (N : Nat) (es : List Edge) (h : Valid N es) (R : GraphRibbon (listedGraph N es h))
  (table : List Nat)
  (ht : ∀d : Dart es.length,table.getD (finProdFinEquiv d).val 0=(finProdFinEquiv (R.rotation d)).val)
  (hd : ∀v : Fin N,degree es v.val≤3)

def outputIncidence : Incidence (N+5*(deficits N es).length) (EncodedISRegularizer.graph N es).length :=
  computedIncidence (regularized_valid N es h) (compiledRibbon N es h R table ht)
    (ISRegularizerDegree.degree_three N es h hd)

theorem output_genus_zero : CoalitionSubdivision.SourceGenusZero (outputIncidence N es h R table ht hd) :=
  computedIncidence_genus_zero _ _ _

theorem output_left (i : Fin (EncodedISRegularizer.graph N es).length) :
    ((outputIncidence N es h R table ht hd (i,0)).1).val=((EncodedISRegularizer.graph N es).get i).1 :=
  computedIncidence_left _ _ _ i

theorem output_right (i : Fin (EncodedISRegularizer.graph N es).length) :
    ((outputIncidence N es h R table ht hd (i,1)).1).val=((EncodedISRegularizer.graph N es).get i).2 :=
  computedIncidence_right _ _ _ i

theorem compile_eq_input (K : Nat) :
    EncodedPlanarCubicInput.compile ((N,es,K),table)=
      (EncodedCoalitionInputSemantics.input (outputIncidence N es h R table ht hd),K+2*(deficits N es).length) := by
  apply Prod.ext
  · exact EncodedCubicIncidenceSemantics.compile_eq_input _ _ _ _ (compiledRibbon_lookup N es h R table ht)
  · rfl

theorem threshold_preserved (K : Nat) :
    (∃s : Fin (N+5*(deficits N es).length) → Bool,
      (∀i,¬(s (CoalitionRibbonSplice.left (outputIncidence N es h R table ht hd) i)=true ∧
        s (CoalitionRibbonSplice.right (outputIncidence N es h R table ht hd) i)=true)) ∧
      ((K+2*(deficits N es).length : Nat) : Int)≤∑v,if s v then (1:Int) else 0) ↔
    (∃s : Nat → Bool,EdgeIndependent es s ∧ K≤selectedCount N s) := by
  rw [←threshold_equivalence N es h K,finite_threshold _ _ (regularized_valid N es h)]
  apply exists_congr
  intro s
  have hl (i) : CoalitionRibbonSplice.left (outputIncidence N es h R table ht hd) i=
      ISRegularizerSemantics.left _ _ (regularized_valid N es h) i := Fin.ext (output_left N es h R table ht hd i)
  have hr (i) : CoalitionRibbonSplice.right (outputIncidence N es h R table ht hd) i=
      ISRegularizerSemantics.right _ _ (regularized_valid N es h) i := Fin.ext (output_right N es h R table ht hd i)
  simp only [hl,hr]
  have he : (∑v,if s v then (1:Int) else 0)=((∑v,if s v then (1:Nat) else 0):Nat) := by
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [he]
  norm_cast

include h R ht hd in
theorem decision_correct (hN : 0<N) (K : Nat)
    (f : SharedPhysicalQuery.Query → RationalInterpolationRuntime.Fraction)
    (hf : ActualPrimalEvaluatorSemantics.Correct f) :
    ActualCoalitionEvaluator.decide f (EncodedPlanarCubicInput.compile ((N,es,K),table))=true ↔
      (∃s : Nat → Bool,EdgeIndependent es s ∧ K≤selectedCount N s) := by
  rw [compile_eq_input N es h R table ht hd K]
  exact (ActualCoalitionEvaluatorSemantics.decision_independent_set _
    (output_genus_zero N es h R table ht hd) (by omega) _ f hf).trans
    (threshold_preserved N es h R table ht hd K)

theorem zero_threshold (es : List Edge) (h : Valid 0 es) (K : Nat) :
    (∃s : Nat → Bool,EdgeIndependent es s ∧ K≤selectedCount 0 s) ↔ K=0 := by
  have he : es=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    have := (h e he).1
    omega
  subst es
  simp [EdgeIndependent,selectedCount_eq_sum]

include h R ht hd in
theorem decide_correct (K : Nat)
    (f : SharedPhysicalQuery.Query → RationalInterpolationRuntime.Fraction)
    (hf : ActualPrimalEvaluatorSemantics.Correct f) :
    EncodedPlanarCubicInput.decide f ((N,es,K),table)=true ↔
      (∃s : Nat → Bool,EdgeIndependent es s ∧ K≤selectedCount N s) := by
  by_cases hn : N=0
  · subst N
    simp only [EncodedPlanarCubicInput.decide,ite_true,beq_iff_eq]
    exact (zero_threshold es h K).symm
  · simp only [EncodedPlanarCubicInput.decide,hn,ite_false]
    exact decision_correct N es h R table ht hd (by omega) K f hf

#print axioms decide_correct
#print axioms compile_eq_input
#print axioms threshold_preserved
#print axioms decision_correct
end SourceCountingReduction.EncodedPlanarCubicInput
