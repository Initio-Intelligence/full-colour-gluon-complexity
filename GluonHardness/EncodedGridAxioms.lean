import GluonHardness.EncodedGridCorrect
import GluonHardness.FirstReturnStableSubset
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.EncodedGridRotation.edgeCount,
      ``SourceCountingReduction.EncodedGridRotation.faceCount,
      ``SourceCountingReduction.EncodedGridRotation.horizontal,
      ``SourceCountingReduction.EncodedGridRotation.vertical,
      ``SourceCountingReduction.EncodedGridRotation.assemble,
      ``SourceCountingReduction.EncodedGridRotation.faceNext,
      ``SourceCountingReduction.EncodedGridRotation.coordinates,
      ``SourceCountingReduction.EncodedGridRotation.boundary,
      ``SourceCountingReduction.EncodedGridRotation.flip,
      ``SourceCountingReduction.EncodedGridRotation.compile,
      ``SourceCountingReduction.EncodedGridRotation.sizeEncoding,
      ``SourceCountingReduction.EncodedGridRotation.indexEncoding,
      ``SourceCountingReduction.EncodedGridRotation.edgeCount_polytime,
      ``SourceCountingReduction.EncodedGridRotation.faceCount_polytime,
      ``SourceCountingReduction.EncodedGridRotation.assemble_polytime,
      ``SourceCountingReduction.EncodedGridRotation.faceNext_polytime,
      ``SourceCountingReduction.EncodedGridRotation.coordinates_polytime,
      ``SourceCountingReduction.EncodedGridRotation.boundary_polytime,
      ``SourceCountingReduction.EncodedGridRotation.flip_polytime,
      ``SourceCountingReduction.EncodedGridRotation.compile_polytime,
      ``SourceCountingReduction.EncodedGridEnumeration.edgeEquiv,
      ``SourceCountingReduction.EncodedGridEnumeration.dartEquiv,
      ``SourceCountingReduction.EncodedGridEnumeration.faceEquiv,
      ``SourceCountingReduction.EncodedGridEnumeration.dart_horizontal,
      ``SourceCountingReduction.EncodedGridEnumeration.dart_vertical,
      ``SourceCountingReduction.EncodedGridEnumeration.face_inner,
      ``SourceCountingReduction.EncodedGridEnumeration.face_outer,
      ``SourceCountingReduction.EncodedGridEnumeration.flip_code,
      ``SourceCountingReduction.EncodedGridEnumeration.cell_code_lt,
      ``SourceCountingReduction.EncodedGridEnumeration.cell_div,
      ``SourceCountingReduction.EncodedGridEnumeration.cell_mod,
      ``SourceCountingReduction.EncodedGridEnumeration.assemble_inner,
      ``SourceCountingReduction.EncodedGridEnumeration.assemble_outer,
      ``SourceCountingReduction.EncodedGridEnumeration.assemble_code,
      ``SourceCountingReduction.EncodedGridEnumeration.next_code,
      ``SourceCountingReduction.EncodedGridEnumeration.coordinateEquiv,
      ``SourceCountingReduction.EncodedGridEnumeration.coordinates_length,
      ``SourceCountingReduction.EncodedGridEnumeration.coordinates_get,
      ``SourceCountingReduction.EncodedGridEnumeration.coordinates_nodup,
      ``SourceCountingReduction.EncodedGridEnumeration.coordinates_index,
      ``SourceCountingReduction.EncodedGridEnumeration.boundary_length,
      ``SourceCountingReduction.EncodedGridEnumeration.boundary_get,
      ``SourceCountingReduction.EncodedGridEnumeration.boundaryPermutation,
      ``SourceCountingReduction.EncodedGridEnumeration.boundary_get_index,
      ``SourceCountingReduction.EncodedGridEnumeration.boundary_nodup,
      ``SourceCountingReduction.EncodedGridEnumeration.boundary_index,
      ``SourceCountingReduction.EncodedGridEnumeration.compile_length,
      ``SourceCountingReduction.EncodedGridEnumeration.compile_get,
      ``SourceCountingReduction.EncodedGridEnumeration.rotationPermutation,
      ``SourceCountingReduction.EncodedGridEnumeration.compile_lookup,
      ``PermutationFirstReturn.restrict_subset_step] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "Encoded grid and stable subset inventory passed (51)."
