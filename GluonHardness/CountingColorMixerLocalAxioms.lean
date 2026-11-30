import GluonHardness.CountingColorMixerLocal
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``CountingColorMixerLocal.next,
      ``CountingColorMixerLocal.alternating,
      ``CountingColorMixerLocal.boolScore,
      ``CountingColorMixerLocal.bool_certificate,
      ``CountingColorMixerLocal.eqWeight,
      ``CountingColorMixerLocal.score,
      ``CountingColorMixerLocal.bits,
      ``CountingColorMixerLocal.score_le_bool,
      ``CountingColorMixerLocal.score_bound,
      ``CountingColorMixerLocal.score_max_iff,
      ``CountingColorMixerLocal.firstCount,
      ``CountingColorMixerLocal.firstCount_eq,
      ``CountingColorMixerLocal.secondCount,
      ``CountingColorMixerLocal.doubleCount,
      ``CountingColorMixerLocal.transition,
      ``CountingColorMixerLocal.doubleCount_eq] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax=>!allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "Color mixer local inventory passed (16)."
