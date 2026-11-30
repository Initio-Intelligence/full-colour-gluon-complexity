import GluonHardness.CNFOrderedRibbonCompiler
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``VariableSubdivision.GraphRibbonTransport.rotation,
      ``VariableSubdivision.GraphRibbonTransport.rotation_commutes,
      ``VariableSubdivision.GraphRibbonTransport.boundary_commutes,
      ``VariableSubdivision.GraphRibbonTransport.transport,
      ``VariableSubdivision.GraphRibbonTransport.edgeDarts,
      ``VariableSubdivision.GraphRibbonTransport.edgeDarts_apply,
      ``VariableSubdivision.GraphRibbonTransport.edgeDarts_flip,
      ``VariableSubdivision.GraphRibbonTransport.transportEdges,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.keyTags,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.keys,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.decodeEdge,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.decodeEdge_clique,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.graph_eq_keys,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.keyTags_nodup,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.keys_nodup,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.mem_keys,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.key_base_mem,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.key_clique_mem,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.keyEquiv,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.graph_length,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.compiledKeyEquiv,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.compiledKey_lookup,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.edgeKey,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.edgeKey_base,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.edgeKey_clause,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.edgeKey_mem,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.edgeKey_injective,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.selectedKey,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.selectedKey_injective,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.selectedKey_surjective,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.selectedKeyEquiv,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.edgeReverse,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.edgeKey_endpoints,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.compiler_edge_bounds,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.compilerGraph,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.compiledSelected,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.compiledEdges,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.compiledReverse,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.compiledSelected_key,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.compiled_endpoints,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.compilerRibbon,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.compilerRibbonOfIncidence,
      ``SourceCountingReduction.CNFOrderedRibbonCompiler.certifiedCompilerRibbon] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "Compiler bridge and ribbon transport inventory passed (43)."
