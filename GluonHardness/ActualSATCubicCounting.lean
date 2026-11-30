import GluonHardness.ExactOneRegularizerCounting
import GluonHardness.ActualSATPhysicalHardness
import Complexity.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-! Unconditional executable counting reduction to the actual certified planar
cubic graph. The target-size count has a known positive integer factor. -/
namespace SourceCountingReduction.ActualSATCubicCounting
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
attribute [local irreducible] SourceCountingReduction.compile SATIncidenceRibbon.actualVariableTable
  ExactOneToOrdinarySAT.compile EncodedCNFIndependent.occurrences EncodedOrderedCNF.graph
  EncodedISRegularizer.graph EncodedISRegularizer.deficits EncodedActualSourceOrders.compile

def compile (φ : CNF Nat) : EncodedISRegularizer.Input :=
  CNFOrderedCubic.compile (ExactOneToOrdinarySAT.fromSAT φ,
    EncodedSATPhysicalInput.next (ActualSATPhysicalHardness.prepared φ))

theorem compile_polytime : ComputableInPolyTime compile encCNF ISRegularizerRuntime.inputEncoding :=
  CNFOrderedCubic.polytime.comp (ExactOneToOrdinarySAT.fromSAT_polytime.pair
    (EncodedSATPhysicalInput.next_polytime.comp ActualSATPhysicalHardness.prepared_polytime))

theorem compile_eq (φ : CNF Nat) : compile φ=SATPlanarCubicSource.fromSAT φ := by
  unfold compile SATPlanarCubicSource.fromSAT
  apply congrArg CNFOrderedCubic.compile
  apply congrArg (fun t=>(ExactOneToOrdinarySAT.fromSAT φ,t))
  exact EncodedSATPhysicalInput.actual_next_eq φ
    (EncodedActualSourceOrders.compile φ).1 (EncodedActualSourceOrders.compile φ).2
    (EncodedActualSourceOrders.reversals_length φ) (EncodedActualSourceOrders.reversals_lookup φ)
    (EncodedActualSourceOrders.variableTable_lookup φ)

def factor (φ : CNF Nat) : Nat :=
  3^(7*(SourceCountingReduction.compile φ).1.length)*2^(SourceCountingReduction.compile φ).1.length

theorem factor_pos (φ : CNF Nat) : 0<factor φ := Nat.mul_pos (by positivity) (by positivity)

theorem count_eq (φ : CNF Nat) :
    CNFOrderedCountingGraph.count (compile φ).1 (compile φ).2.1 (compile φ).2.2=
      factor φ*SharpSAT φ := by
  rw [compile_eq]
  exact ExactOneRegularizerCounting.fromSAT_count φ (SATPlanarCubicSource.certificate φ)

theorem count_div_factor (φ : CNF Nat) :
    CNFOrderedCountingGraph.count (compile φ).1 (compile φ).2.1 (compile φ).2.2 / factor φ=SharpSAT φ := by
  rw [count_eq,Nat.mul_div_right _ (factor_pos φ)]

theorem sourceClauses_polytime : ComputableInPolyTime
    (fun φ : CNF Nat=>(SourceCountingReduction.compile φ).1.length) encCNF encUnary := by
  have hc := (ComputableInPolyTime.fst _ _).comp SourceCountingReduction.computableInPolyTime_compile
  have hl : ComputableInPolyTime (fun ψ : CNF Nat=>ψ.length) encCNF encUnary := by fun_prop
  exact hl.comp hc

theorem factor_polytime : ComputableInPolyTime factor encCNF encNat := by
  have he : ComputableInPolyTime (fun φ : CNF Nat=>7*(SourceCountingReduction.compile φ).1.length)
      encCNF encUnary := by
    exact (show ComputableInPolyTime (fun n : Nat=>7*n) encUnary encUnary by fun_prop).comp sourceClauses_polytime
  exact ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_pow' (by fun_prop) he)
    (ComputableInPolyTime.binary_pow' (by fun_prop) sourceClauses_polytime)

def postprocess (x : CNF Nat × Nat) : Nat := x.2 / factor x.1

theorem postprocess_polytime : ComputableInPolyTime postprocess (encPair encCNF encNat) encNat := by
  exact .of_tidy (ComputableTidilyInPolyTime.binary_div' (by fun_prop)
    (factor_polytime.comp (ComputableInPolyTime.fst _ _)).tidy)

theorem postprocess_correct (φ : CNF Nat) :
    postprocess (φ,CNFOrderedCountingGraph.count (compile φ).1 (compile φ).2.1 (compile φ).2.2)=SharpSAT φ :=
  count_div_factor φ

#print axioms factor_polytime
#print axioms postprocess_polytime
#print axioms compile_polytime
#print axioms count_eq
#print axioms count_div_factor
end SourceCountingReduction.ActualSATCubicCounting
