import GluonHardness.SubdivisionGraphRibbon
import GluonHardness.CoalitionRibbonGraph
import GluonHardness.CoalitionWeightClasses

/-! The actual classed-subdivision counting queries inherit the constructed
coalition ribbon, and their proper-color counts are the decoder's count inputs. -/
noncomputable section
namespace CoalitionSubdivision
open SubdivisionInterpolation Color.MedialNetwork Color.RibbonEuler
open CoalitionRibbonSplice

abbrev SourceGenusZero {N M : Nat} (ι : Incidence N M) :=
  (vertexCycleCount (sourceRotation ι) : Int)-M+
    boundaryCycleCount (sourceRotation ι) (selected Finset.univ)=
    2*componentCount (sourceRotation ι) Finset.univ

def indexedGraph {N M : Nat} (ι : Incidence N M) (C : Int) : EdgeList (N*7+M*10) (N*13+M*37) where
  left i := CoalitionWeightClasses.vertexEquiv N M (indexedEdge ι C i).1
  right i := CoalitionWeightClasses.vertexEquiv N M (indexedEdge ι C i).2.1

def indexedRibbon {N M : Nat} (ι : Incidence N M) (C : Int) (hsource : SourceGenusZero ι) :
    VariableSubdivision.GraphRibbon (indexedGraph ι C) where
  rotation := standardRotation ι
  label d := CoalitionWeightClasses.vertexEquiv N M (standardVertex ι d)
  surjective := (CoalitionWeightClasses.vertexEquiv N M).surjective.comp (standardVertex_surjective ι)
  sameCycle d f := by rw [standardVertex_sameCycle_iff ι hsource]; exact (Equiv.apply_eq_iff_eq _).symm
  left i := congrArg (CoalitionWeightClasses.vertexEquiv N M) (congrArg Prod.fst (indexedEdge_incidence ι C i))
  right i := congrArg (CoalitionWeightClasses.vertexEquiv N M) (congrArg Prod.snd (indexedEdge_incidence ι C i))
  euler := genus_zero ι hsource

def reindexGraph {v e f : Nat} (g : EdgeList v e) (h : e=f) : EdgeList v f where
  left i := g.left (Fin.cast h.symm i)
  right i := g.right (Fin.cast h.symm i)

def reindexRibbon {v e f : Nat} {g : EdgeList v e} (R : VariableSubdivision.GraphRibbon g) (h : e=f) :
    VariableSubdivision.GraphRibbon (reindexGraph g h) := by
  subst f
  exact R

theorem compiled_length {N M : Nat} (ι : Incidence N M) (C : Int) :
    N*13+M*37=(CoalitionOrientedGraphCompiler.compile (left ι) (right ι) (leftPort ι) (rightPort ι) C).length := by
  rw [CoalitionOrientedGraphCompiler.edge_count]
  omega

theorem indexed_get {N M : Nat} (ι : Incidence N M) (C : Int)
    (i : Fin (CoalitionOrientedGraphCompiler.compile (left ι) (right ι) (leftPort ι) (rightPort ι) C).length) :
    (CoalitionOrientedGraphCompiler.compile (left ι) (right ι) (leftPort ι) (rightPort ι) C).get i=
      indexedEdge ι C (Fin.cast (compiled_length ι C).symm i) := by
  have hi : i.val<N*13+M*37 := i.isLt.trans_eq (compiled_length ι C).symm
  have h := List.getElem_ofFn (f := indexedEdge ι C) (i := i.val)
    (by simpa only [List.length_ofFn] using hi)
  simpa only [indexedEdge_list,Fin.coe_cast,List.get_eq_getElem,Fin.cast] using h

theorem reindexGraph_eq {N M : Nat} (ι : Incidence N M) (C : Int) :
    reindexGraph (indexedGraph ι C) (compiled_length ι C)=
      CoalitionWeightClasses.graph (left ι) (right ι) (leftPort ι) (rightPort ι) C := by
  have hl : (reindexGraph (indexedGraph ι C) (compiled_length ι C)).left=
      (CoalitionWeightClasses.graph (left ι) (right ι) (leftPort ι) (rightPort ι) C).left := by
    funext i
    change CoalitionWeightClasses.vertexEquiv N M (indexedEdge ι C (Fin.cast _ i)).1=_
    rw [← indexed_get]
    rfl
  have hr : (reindexGraph (indexedGraph ι C) (compiled_length ι C)).right=
      (CoalitionWeightClasses.graph (left ι) (right ι) (leftPort ι) (rightPort ι) C).right := by
    funext i
    change CoalitionWeightClasses.vertexEquiv N M (indexedEdge ι C (Fin.cast _ i)).2.1=_
    rw [← indexed_get]
    rfl
  exact congrArg₂ EdgeList.mk hl hr

def compiledRibbon {N M : Nat} (ι : Incidence N M) (C : Int) (hsource : SourceGenusZero ι) :
    VariableSubdivision.GraphRibbon
      (CoalitionWeightClasses.graph (left ι) (right ι) (leftPort ι) (rightPort ι) C) :=
  reindexGraph_eq ι C ▸ reindexRibbon (indexedRibbon ι C hsource) (compiled_length ι C)

def queryGraph {N M : Nat} (ι : Incidence N M) (C : Int) (B j : Nat) :=
  VariableSubdivision.classedGraph
    (CoalitionWeightClasses.graph (left ι) (right ι) (leftPort ι) (rightPort ι) C)
    (CoalitionWeightClasses.classes (left ι) (right ι) (leftPort ι) (rightPort ι) C) B j

def queryRibbon {N M : Nat} (ι : Incidence N M) (C : Int) (hsource : SourceGenusZero ι) (B j : Nat) :
    VariableSubdivision.GraphRibbon (queryGraph ι C B j) :=
  VariableSubdivision.subdivideRibbon (compiledRibbon ι C hsource)
    (fun i => 2*(j*B^(CoalitionWeightClasses.classes (left ι) (right ι) (leftPort ι) (rightPort ι) C i).val)-1)

theorem query_count {N M : Nat} (ι : Incidence N M) (C : Int) (B j : Nat) (hB : 1≤B) (hj : 1≤j) :
    properColoringCount (queryGraph ι C B j)=ClassedSubdivision.count
      (CoalitionWeightClasses.graph (left ι) (right ι) (leftPort ι) (rightPort ι) C)
      (CoalitionWeightClasses.classes (left ι) (right ι) (leftPort ι) (rightPort ι) C) B j :=
  VariableSubdivision.classed_count _ _ B j hB hj

#print axioms indexedRibbon
#print axioms compiledRibbon
#print axioms queryRibbon
#print axioms query_count
end CoalitionSubdivision
