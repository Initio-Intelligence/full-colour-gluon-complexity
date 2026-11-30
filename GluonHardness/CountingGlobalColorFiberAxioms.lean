import GluonHardness.CountingGlobalColorFiberEquiv
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
    ``CountingGlobalColorFiber.WheelColors,
    ``CountingGlobalColorFiber.ChainColors,
    ``CountingGlobalColorFiber.StripColors,
    ``CountingGlobalColorFiber.Pieces,
    ``CountingGlobalColorFiber.terminalColor,
    ``CountingGlobalColorFiber.Compatible,
    ``CountingGlobalColorFiber.restrict,
    ``CountingGlobalColorFiber.restrict_compatible,
    ``CountingGlobalColorFiber.join,
    ``CountingGlobalColorFiber.join_terminal,
    ``CountingGlobalColorFiber.join_strip,
    ``CountingGlobalColorFiber.join_restrict,
    ``CountingGlobalColorFiber.restrict_join,
    ``CountingGlobalColorFiber.colorsEquiv,
    ``CountingGlobalColorFiber.numberedColorsEquiv,
    ``CountingGlobalColorFiber.wheelBoundary,
    ``CountingGlobalColorFiber.wheelBoundary_state,
    ``CountingGlobalColorFiber.chainPairs,
    ``CountingGlobalColorFiber.strip_input,
    ``CountingGlobalColorFiber.strip_output,
    ``CountingGlobalColorFiber.chainPair_inside,
    ``CountingGlobalColorFiber.compatible_iff,
    ``CountingGlobalColorFiber.chainPairs_fiber,
    ``CountingGlobalColorFiber.literalPieces,
    ``CountingGlobalColorFiber.literalPieces_compatible,
    ``CountingGlobalColorFiber.Maximal,
    ``CountingGlobalColorFiber.MaxPieces,
    ``CountingGlobalColorFiber.GlobalFiber,
    ``CountingGlobalColorFiber.globalPiecesEquiv,
    ``CountingGlobalColorFiber.toLiteral,
    ``CountingGlobalColorFiber.fromLiteral,
    ``CountingGlobalColorFiber.literalPieces_injective,
    ``CountingGlobalColorFiber.piecesLiteralEquiv,
    ``CountingGlobalColorFiber.globalLiteralEquiv,
    ``CountingGlobalColorFiber.global_card_sample,
    ``CountingGlobalColorFiber.NumberedGlobalFiber,
    ``CountingGlobalColorFiber.numberedGlobalEquiv,
    ``CountingGlobalColorFiber.numbered_card_sample] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "Global color fiber inventory passed (38)."
