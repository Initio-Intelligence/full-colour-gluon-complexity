import GluonHardness.EncodedCoalitionGraphSemantics
import GluonHardness.EncodedCoalitionRotationSemantics
import GluonHardness.CoalitionSubdivision
import GluonHardness.ExplicitSubdivisionRibbon

namespace SourceCountingReduction.EncodedCoalitionSemantics
open CoalitionRibbonSplice CoalitionSubdivision
open EncodedCoalitionInputSemantics EncodedCoalitionGraphSemantics EncodedCoalitionRotationSemantics
open Color.EncodedMedialTableSemantics VariableSubdivision SubdivisionInterpolation
set_option maxHeartbeats 2000000

 theorem rotationTable_reindex {v e f : Nat} {g : EdgeList v e} (R : GraphRibbon g) (h : e=f) :
    rotationTable (reindexRibbon R h).rotation=rotationTable R.rotation := by
  subst f
  rfl

 theorem rotationTable_cast {v e : Nat} {g h : EdgeList v e} (hh : g=h) (R : GraphRibbon g) :
    rotationTable (hh ▸ R).rotation=rotationTable R.rotation := by
  subst h
  rfl

 theorem compiled_rotationTable {N M : Nat} (ι : Incidence N M) (C : Int)
    (hsource : SourceGenusZero ι) :
    rotationTable (compiledRibbon ι C hsource).rotation=rotationTable (standardRotation ι) := by
  unfold compiledRibbon
  rw [rotationTable_cast,rotationTable_reindex]
  rfl

 theorem compile_correct {N M : Nat} (ι : Incidence N M) (C : Int) (hC : 1<C)
    (hsource : SourceGenusZero ι) :
    EncodedCoalition.compile (input ι)=
      (N*7+M*10,(EncodedSubdivisionEnumeration.edgeValues
        (CoalitionWeightClasses.graph (left ι) (right ι) (leftPort ι) (rightPort ι) C),
        (List.ofFn (fun i => (CoalitionWeightClasses.classes (left ι) (right ι) (leftPort ι) (rightPort ι) C i).val),
        rotationTable (compiledRibbon ι C hsource).rotation))) := by
  unfold EncodedCoalition.compile
  rw [graph_edges_eq ι C hC,graph_classes_eq ι C hC,rotationTable_eq,compiled_rotationTable]
  simp only [input]
  congr 2 <;> omega

#print axioms rotationTable_reindex
#print axioms rotationTable_cast
#print axioms compiled_rotationTable
#print axioms compile_correct
end SourceCountingReduction.EncodedCoalitionSemantics
