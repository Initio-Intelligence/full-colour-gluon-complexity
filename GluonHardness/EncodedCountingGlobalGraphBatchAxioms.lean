import GluonHardness.EncodedCountingGlobalGraphBatchSemantics
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
    ``EncodedCountingGlobalGraphBatch.Input,
    ``EncodedCountingGlobalGraphBatch.inputEncoding,
    ``EncodedCountingGlobalGraphBatch.sampleInput,
    ``EncodedCountingGlobalGraphBatch.sample,
    ``EncodedCountingGlobalGraphBatch.datas,
    ``EncodedCountingGlobalGraphBatch.compile,
    ``EncodedCountingGlobalGraphBatch.sampleInput_polytime,
    ``EncodedCountingGlobalGraphBatch.sample_polytime,
    ``EncodedCountingGlobalGraphBatch.datas_polytime,
    ``EncodedCountingGlobalGraphBatch.compile_polytime,
    ``EncodedCountingGlobalGraphBatch.datas_length,
    ``EncodedCountingGlobalGraphBatch.datas_lookup,
    ``EncodedCountingGlobalGraphBatch.sample_eq,
    ``EncodedCountingGlobalGraphBatch.datas_actual,
    ``EncodedCountingGlobalGraphBatch.recover_correct_local] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "Native global sample batch inventory passed (15)."
