import GluonHardness.EncodedCountingGlobalRotation
import GluonHardness.EncodedCountingGlobalRotationTables
import GluonHardness.EncodedCountingGlobalRotationLocal
import GluonHardness.EncodedCountingGlobalRotationCoordinates
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
    ``EncodedCountingGlobalRotation.Input,
    ``EncodedCountingGlobalRotation.inputEncoding,
    ``EncodedCountingGlobalRotation.chainTable,
    ``EncodedCountingGlobalRotation.wheelTable,
    ``EncodedCountingGlobalRotation.stripSize,
    ``EncodedCountingGlobalRotation.leftSize,
    ``EncodedCountingGlobalRotation.longSize,
    ``EncodedCountingGlobalRotation.stripPrev,
    ``EncodedCountingGlobalRotation.leftNext,
    ``EncodedCountingGlobalRotation.longNext,
    ``EncodedCountingGlobalRotation.longTable,
    ``EncodedCountingGlobalRotation.longPrev,
    ``EncodedCountingGlobalRotation.globalize,
    ``EncodedCountingGlobalRotation.baseNext,
    ``EncodedCountingGlobalRotation.front,
    ``EncodedCountingGlobalRotation.back,
    ``EncodedCountingGlobalRotation.wheelCut,
    ``EncodedCountingGlobalRotation.cutCode,
    ``EncodedCountingGlobalRotation.cutCodes,
    ``EncodedCountingGlobalRotation.coarseInverse,
    ``EncodedCountingGlobalRotation.spliceInverse,
    ``EncodedCountingGlobalRotation.compile,
    ``EncodedCountingGlobalRotationTables.number_swap,
    ``EncodedCountingGlobalRotationTables.table_eq,
    ``EncodedCountingGlobalRotationTables.idxOf_ofFn,
    ``EncodedCountingGlobalRotationTables.inverse_lookup,
    ``EncodedCountingGlobalRotationLocal.stripCode,
    ``EncodedCountingGlobalRotationLocal.leftCode,
    ``EncodedCountingGlobalRotationLocal.longCode,
    ``EncodedCountingGlobalRotationLocal.leftNumber,
    ``EncodedCountingGlobalRotationLocal.longNumber,
    ``EncodedCountingGlobalRotationLocal.stripCode_number,
    ``EncodedCountingGlobalRotationLocal.leftNumber_chain,
    ``EncodedCountingGlobalRotationLocal.leftNumber_strip,
    ``EncodedCountingGlobalRotationLocal.longNumber_left,
    ``EncodedCountingGlobalRotationLocal.longNumber_right,
    ``EncodedCountingGlobalRotationLocal.leftNumber_injective,
    ``EncodedCountingGlobalRotationLocal.longNumber_injective,
    ``EncodedCountingGlobalRotationLocal.chain_next,
    ``EncodedCountingGlobalRotationLocal.strip_table,
    ``EncodedCountingGlobalRotationLocal.strip_prev,
    ``EncodedCountingGlobalRotationLocal.strip_inverse_number,
    ``EncodedCountingGlobalRotationLocal.strip_flip_twice,
    ``EncodedCountingGlobalRotationLocal.left_rotation,
    ``EncodedCountingGlobalRotationLocal.long_rotation,
    ``EncodedCountingGlobalRotationLocal.longTable_length,
    ``EncodedCountingGlobalRotationLocal.long_table,
    ``EncodedCountingGlobalRotationLocal.long_prev,
    ``EncodedCountingGlobalRotationCoordinates.number,
    ``EncodedCountingGlobalRotationCoordinates.number_wheel,
    ``EncodedCountingGlobalRotationCoordinates.number_chain,
    ``EncodedCountingGlobalRotationCoordinates.number_left,
    ``EncodedCountingGlobalRotationCoordinates.number_right,
    ``EncodedCountingGlobalRotationCoordinates.globalize_number] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "Native rotation local inventory passed (54)."
