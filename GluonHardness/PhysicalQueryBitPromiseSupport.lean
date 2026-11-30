import GluonHardness.PhysicalQueryBitPromise
import GluonHardness.ActualCoalitionQuerySupport
import GluonHardness.ActualCoalitionEvaluatorSemantics

/-! The particle-count encoding bound on the literal nonadaptive coalition
query support, including every subdivision sample. -/
noncomputable section
namespace SourceCountingReduction.PhysicalQueryBitPromise
open Turing.MultiTapeTM Color.MedialNetwork Color.EncodedMedialTableSemantics
open ActualCoalitionEvaluator ActualCoalitionEvaluatorSemantics ActualCoalitionQuerySupport ActualCoalitionParameters
open CoalitionRibbonSplice CoalitionSubdivision EncodedCoalitionInputSemantics
open SubdivisionInterpolation VariableSubdivision EncodedSubdivisionEnumeration
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
attribute [local irreducible] EncodedPrimalQueries.compile EncodedCoalition.compile

theorem sample_bound (P : Polynomial Nat)
    (hP : ∀(m : Nat),0<m → ∀(σ : Equiv.Perm (Dart m)) (q : SharedPhysicalQuery.Query),
      q∈(EncodedPrimalQueries.compile (m,rotationTable σ)).flatten.flatten →
        (SharedPhysicalQueryRuntime.queryEncoding q).length≤P.eval q.1.2.length)
    {v e : Nat} (g : EdgeList v e) (classes : Fin e → Fin 7) (R : GraphRibbon g)
    (he : 0<e) (j : Nat) (q : SharedPhysicalQuery.Query)
    (hq : q∈sampleQueries (data g classes R) j) :
    (SharedPhysicalQueryRuntime.queryEncoding q).length≤P.eval q.1.2.length := by
  let n := fun i : Fin e=>2*((j+1)*(e+1)^(classes i).val)-1
  have hn : 0<∑i : Fin e,(n i+1) :=
    Finset.sum_pos (fun i _=>Nat.succ_pos (n i)) ⟨⟨0,he⟩,Finset.mem_univ _⟩
  unfold sampleQueries at hq
  rw [sampleGraph_eq] at hq
  simp only [primalQueries,physicalInput,edgeValues,List.length_ofFn,sourceTable_eq] at hq
  exact hP _ hn (explicitRotation R.rotation n) q hq

/-- Uniform polynomial in each query's own particle count, for the complete
literal support on every nonempty cubic source with genuine planar rotation. -/
theorem coalition_polynomial_bound : ∃P : Polynomial Nat,∀(N M : Nat)
    (ι : Incidence N M),SourceGenusZero ι → 0<N → ∀(K : Nat) (q : SharedPhysicalQuery.Query),
      q∈queries (input ι,K) →
        (SharedPhysicalQueryRuntime.queryEncoding q).length≤P.eval q.1.2.length := by
  obtain ⟨P,hP⟩ := primal_polynomial_bound
  refine ⟨P,?_⟩
  intro N M ι hsource hN K q hq
  let g := CoalitionWeightClasses.graph (left ι) (right ι) (leftPort ι) (rightPort ι) (coefficient N)
  let cs := CoalitionWeightClasses.classes (left ι) (right ι) (leftPort ι) (rightPort ι) (coefficient N)
  let R := compiledRibbon ι (coefficient N) hsource
  have he : 0<(CoalitionOrientedGraphCompiler.compile (left ι) (right ι) (leftPort ι) (rightPort ι) (coefficient N)).length := by
    rw [CoalitionOrientedGraphCompiler.edge_count]
    omega
  have hcompile : EncodedCoalition.compile (input ι)=data g cs R :=
    EncodedCoalitionSemantics.compile_correct ι (coefficient N) (by unfold coefficient; omega) hsource
  unfold queries at hq
  obtain ⟨qs,hqs,hq⟩ := List.mem_flatten.mp hq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hqs
  rw [hcompile] at hq
  exact sample_bound P hP g cs R he j q hq

#print axioms coalition_polynomial_bound
end SourceCountingReduction.PhysicalQueryBitPromise
