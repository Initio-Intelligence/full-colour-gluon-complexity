import GluonHardness.EncodedCoalitionRuntime
import GluonHardness.ActualCoalitionEvaluatorRuntime
import Lean.Util.CollectAxioms
#print axioms SourceCountingReduction.EncodedCoalitionRuntime.piece_polytime
#print axioms SourceCountingReduction.EncodedCoalitionRuntime.wheel_polytime
#print axioms SourceCountingReduction.EncodedCoalitionRuntime.corner_polytime
#print axioms SourceCountingReduction.EncodedCoalitionRuntime.edgeNodes_polytime
#print axioms SourceCountingReduction.EncodedCoalitionRuntime.edges_polytime
#print axioms SourceCountingReduction.EncodedCoalitionRuntime.wheelCode_polytime
#print axioms SourceCountingReduction.EncodedCoalitionRuntime.frontCode_polytime
#print axioms SourceCountingReduction.EncodedCoalitionRuntime.backCode_polytime
#print axioms SourceCountingReduction.EncodedCoalitionRuntime.baseRotation_polytime
#print axioms SourceCountingReduction.EncodedCoalitionRuntime.spliceWheel_polytime
#print axioms SourceCountingReduction.EncodedCoalitionRuntime.spliceFront_polytime
#print axioms SourceCountingReduction.EncodedCoalitionRuntime.spliceBack_polytime
#print axioms SourceCountingReduction.EncodedCoalitionRuntime.splice_polytime
#print axioms SourceCountingReduction.EncodedCoalitionRuntime.rotationTable_polytime
#print axioms SourceCountingReduction.EncodedCoalitionRuntime.compile_polytime
#print axioms SourceCountingReduction.ActualCoalitionEvaluatorRuntime.classPower_polytime
#print axioms SourceCountingReduction.ActualCoalitionEvaluatorRuntime.subdivisionInput_polytime
#print axioms SourceCountingReduction.ActualCoalitionEvaluatorRuntime.sampleGraph_polytime
#print axioms SourceCountingReduction.ActualCoalitionEvaluatorRuntime.physicalInput_polytime
#print axioms SourceCountingReduction.ActualCoalitionEvaluatorRuntime.count_polytime
#print axioms SourceCountingReduction.ActualCoalitionEvaluatorRuntime.answers_polytime
#print axioms SourceCountingReduction.ActualCoalitionEvaluatorRuntime.decide_polytime
#print axioms SourceCountingReduction.ActualCoalitionEvaluator.classPower_eq
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.EncodedCoalitionRuntime.piece_polytime,
      ``SourceCountingReduction.EncodedCoalitionRuntime.wheel_polytime,
      ``SourceCountingReduction.EncodedCoalitionRuntime.corner_polytime,
      ``SourceCountingReduction.EncodedCoalitionRuntime.edgeNodes_polytime,
      ``SourceCountingReduction.EncodedCoalitionRuntime.edges_polytime,
      ``SourceCountingReduction.EncodedCoalitionRuntime.wheelCode_polytime,
      ``SourceCountingReduction.EncodedCoalitionRuntime.frontCode_polytime,
      ``SourceCountingReduction.EncodedCoalitionRuntime.backCode_polytime,
      ``SourceCountingReduction.EncodedCoalitionRuntime.baseRotation_polytime,
      ``SourceCountingReduction.EncodedCoalitionRuntime.spliceWheel_polytime,
      ``SourceCountingReduction.EncodedCoalitionRuntime.spliceFront_polytime,
      ``SourceCountingReduction.EncodedCoalitionRuntime.spliceBack_polytime,
      ``SourceCountingReduction.EncodedCoalitionRuntime.splice_polytime,
      ``SourceCountingReduction.EncodedCoalitionRuntime.rotationTable_polytime,
      ``SourceCountingReduction.EncodedCoalitionRuntime.compile_polytime,
      ``SourceCountingReduction.ActualCoalitionEvaluatorRuntime.classPower_polytime,
      ``SourceCountingReduction.ActualCoalitionEvaluatorRuntime.subdivisionInput_polytime,
      ``SourceCountingReduction.ActualCoalitionEvaluatorRuntime.sampleGraph_polytime,
      ``SourceCountingReduction.ActualCoalitionEvaluatorRuntime.physicalInput_polytime,
      ``SourceCountingReduction.ActualCoalitionEvaluatorRuntime.count_polytime,
      ``SourceCountingReduction.ActualCoalitionEvaluatorRuntime.answers_polytime,
      ``SourceCountingReduction.ActualCoalitionEvaluatorRuntime.decide_polytime,
      ``SourceCountingReduction.ActualCoalitionEvaluator.classPower_eq] do
    let axs ← collectAxioms name
    let bad := axs.filter fun ax => !allowed.contains ax
    unless bad.isEmpty do
      throwError "Unexpected axioms for {name}: {bad}"
  logInfo "Actual coalition runtime closures passed."
