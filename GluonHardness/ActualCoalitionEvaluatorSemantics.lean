import GluonHardness.EncodedCoalitionSemantics
import GluonHardness.ActualCoalitionEvaluator
import GluonHardness.ActualRibbonEvaluator
import GluonHardness.ActualCoalitionParametersSemantics

namespace SourceCountingReduction.ActualCoalitionEvaluatorSemantics
open ActualCoalitionEvaluator RationalInterpolationRuntime
open CoalitionRibbonSplice CoalitionSubdivision SubdivisionInterpolation VariableSubdivision
open Color.EncodedMedialTableSemantics EncodedSubdivisionEnumeration
open EncodedCoalitionInputSemantics ActualCoalitionParameters
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

 def data {v e : Nat} (g : EdgeList v e) (classes : Fin e → Fin 7) (R : GraphRibbon g) :
    EncodedCoalition.Output :=
  (v,(edgeValues g,(List.ofFn (fun i => (classes i).val),rotationTable R.rotation)))

 theorem sourceTable_eq {e : Nat} (σ : Equiv.Perm (Color.MedialNetwork.Dart e)) :
    sourceTable σ=rotationTable σ := by simp only [sourceTable,rotationTable,dartValue_eq]

 theorem subdivisionInput_eq {v e : Nat} (g : EdgeList v e) (classes : Fin e → Fin 7)
    (R : GraphRibbon g) (j : Nat) :
    subdivisionInput (data g classes R) j=
      (v,(edgeValues g,(List.ofFn (fun i => 2*((j+1)*(e+1)^(classes i).val)-1),sourceTable R.rotation))) := by
  simp [subdivisionInput,data,edgeValues,List.map_ofFn,Function.comp_def,classPower_eq,sourceTable_eq]

 theorem sampleGraph_eq {v e : Nat} (g : EdgeList v e) (classes : Fin e → Fin 7)
    (R : GraphRibbon g) (j : Nat) :
    sampleGraph (data g classes R) j=
      let n := fun i => 2*((j+1)*(e+1)^(classes i).val)-1
      (v+∑ i,n i,(edgeValues (explicitGraph g n),sourceTable (explicitRotation R.rotation n))) := by
  rw [sampleGraph,subdivisionInput_eq,EncodedSubdivisionEnumeration.compile_correct]

 theorem count_value {v e : Nat} (g : EdgeList v e) (classes : Fin e → Fin 7)
    (R : GraphRibbon g) (he : 0<e) (j : Nat)
    (f : SharedPhysicalQuery.Query → Fraction) (hc : ActualPrimalEvaluatorSemantics.Correct f) :
    value (count f (sampleGraph (data g classes R) j))=
      (ClassedSubdivision.count g classes (e+1) (j+1) : Rat) := by
  rw [sampleGraph_eq]
  let n := fun i => 2*((j+1)*(e+1)^(classes i).val)-1
  have hn : 0<∑ i : Fin e,(n i+1) := by
    exact Finset.sum_pos (fun i _ => Nat.succ_pos (n i)) ⟨⟨0,he⟩,Finset.mem_univ _⟩
  have hr := ActualRibbonEvaluator.coloring_count hn (explicitRibbon R n) f hc
  change ActualPrimalEvaluator.recover f ((∑ i : Fin e,(n i+1),rotationTable (explicitRibbon R n).rotation),v+∑ i,n i)=
    (properColoringCount (explicitGraph g n) : Int) at hr
  unfold count physicalInput value
  simp only [edgeValues,List.length_ofFn,sourceTable_eq,Int.cast_one,div_one]
  change (ActualPrimalEvaluator.recover f
    ((∑ i : Fin e,(n i+1),rotationTable (explicitRibbon R n).rotation),v+∑ i,n i) : Rat)=_
  rw [hr]
  norm_cast
  rw [explicit_count]
  exact VariableSubdivision.classed_count g classes (e+1) (j+1) (by omega) (by omega)

 theorem answers_eq {v e : Nat} (g : EdgeList v e) (classes : Fin e → Fin 7)
    (R : GraphRibbon g) (f : SharedPhysicalQuery.Query → Fraction) :
    ActualCoalitionEvaluator.answers f (data g classes R)=
      List.ofFn (fun i : Fin (ActualClassedRecovery.sampleCount e) =>
        count f (sampleGraph (data g classes R) i.val)) := by
  simp only [ActualCoalitionEvaluator.answers,data,edgeValues,List.length_ofFn]
  exact EncodedCoalitionGraphSemantics.map_range _ _

 theorem decision_independent_set {N M : Nat} (ι : Incidence N M)
    (hsource : SourceGenusZero ι) (hN : 0<N) (K : Nat)
    (f : SharedPhysicalQuery.Query → Fraction) (hc : ActualPrimalEvaluatorSemantics.Correct f) :
    ActualCoalitionEvaluator.decide f (input ι,K)=true ↔
      ∃ s : Fin N → Bool,(∀ j,¬(s (left ι j)=true ∧ s (right ι j)=true)) ∧
        (K : Int)≤∑ i : Fin N,if s i then (1 : Int) else 0 := by
  let g := CoalitionWeightClasses.graph (left ι) (right ι) (leftPort ι) (rightPort ι) (coefficient N)
  let cs := CoalitionWeightClasses.classes (left ι) (right ι) (leftPort ι) (rightPort ι) (coefficient N)
  let R := compiledRibbon ι (coefficient N) hsource
  have he : 0<(CoalitionOrientedGraphCompiler.compile (left ι) (right ι) (leftPort ι) (rightPort ι) (coefficient N)).length := by
    rw [CoalitionOrientedGraphCompiler.edge_count]
    omega
  have hcompile : EncodedCoalition.compile (input ι)=data g cs R :=
    EncodedCoalitionSemantics.compile_correct ι (coefficient N) (by unfold coefficient; omega) hsource
  unfold ActualCoalitionEvaluator.decide
  rw [hcompile]
  dsimp only
  rw [answers_eq]
  exact ActualCoalitionParametersSemantics.decision_independent_set
    (left ι) (right ι) (leftPort ι) (rightPort ι) hN
    (fun i => count f (sampleGraph (data g cs R) i.val))
    (fun _ => by simp [count]) (fun i => count_value g cs R he i.val f hc)

#print axioms subdivisionInput_eq
#print axioms sampleGraph_eq
#print axioms count_value
#print axioms answers_eq
#print axioms decision_independent_set
end SourceCountingReduction.ActualCoalitionEvaluatorSemantics
