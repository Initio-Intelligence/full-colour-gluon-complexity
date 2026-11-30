import GluonHardness.DrawingEndpointTable
import GluonHardness.EncodedSourceRoutes

/-! Actual polynomial-time source rotation production from unrestricted SAT.
The numeric compiler follows the emitted drawing and proves agreement with the
semantic source ribbon, without an externally supplied rotation certificate. -/
set_option maxRecDepth 10000
namespace SourceCountingReduction.EncodedSourceRotation
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

def compile (φ : CNF Nat) : List Nat :=
  EncodedDrawingEndpoints.compile (EncodedSourceRoutes.gridBound φ) (EncodedSourceRoutes.gridBound φ)
    (EncodedSourceRoutes.routes φ)

attribute [local irreducible] EncodedDrawingEndpoints.compile EncodedSourceRoutes.gridBound EncodedSourceRoutes.routes

theorem compile_polytime : ComputableInPolyTime compile encCNF (encList encUnary) := by
  have hb : ComputableInPolyTime (fun φ : CNF Nat=>(EncodedSourceRoutes.gridBound φ,EncodedSourceRoutes.gridBound φ))
      encCNF EncodedDrawingEndpoints.pairEncoding :=
    EncodedSourceRoutes.gridBound_polytime.pair EncodedSourceRoutes.gridBound_polytime
  unfold compile
  exact EncodedDrawingEndpoints.compile_polytime.comp (hb.pair EncodedSourceRoutes.routes_polytime)

theorem compile_length (φ : CNF Nat) :
    (compile φ).length=(Cslib.Complexity.SAT.incidenceGraph (SourceCountingReduction.compile φ).1).2.length*2 := by
  simp only [compile,EncodedDrawingEndpoints.compile,EncodedRibbonReindex.compile,List.length_map]
  exact DrawingEndpointTable.coordinates_length _ (EncodedSourceRoutes.routes_length φ)

open Color.MedialNetwork

theorem compile_lookup (φ : CNF Nat)
    (a : Dart (Cslib.Complexity.SAT.incidenceGraph (SourceCountingReduction.compile φ).1).2.length) :
    (compile φ).getD (finProdFinEquiv a).val 0=
      (finProdFinEquiv ((DrawingSATIncidence.compiledRibbon φ).rotation a)).val := by
  have hh := DrawingEndpointTable.compile_lookup (drawing_compile φ) (DrawingSATIncidence.compiled_fits φ)
    (DrawingSATIncidence.source_incident (drawing_compile φ)
      (DrawingSATIncidence.incidence_no_isolated (SourceCountingReduction.compile φ).1
        (fun c hc=>by rw [((syntax_compile φ).1 c hc).1]; decide)))
    (EncodedSourceRoutes.routes φ) (EncodedSourceRoutes.routes_length φ)
    (fun i=>EncodedSourceRoutes.routes_lookup φ i.val i.isLt) (finProdFinEquiv a)
  simpa only [Equiv.symm_apply_apply,compile,EncodedSourceRoutes.gridBound,
    DrawingSATIncidence.compiledRibbon,DrawingSATIncidence.ribbon] using hh

#print axioms compile_polytime
#print axioms compile_lookup
end SourceCountingReduction.EncodedSourceRotation
