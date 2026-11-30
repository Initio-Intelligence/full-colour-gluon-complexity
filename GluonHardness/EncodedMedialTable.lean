import GluonHardness.EncodedChainTable
/-! An explicit dart-rotation array is compiled to a colored query word. -/
namespace EncodedMedialTable
open EncodedGadgetTable

def wireRecord (rotation : List Nat) (dart : Nat) : Wire :=
  let next := rotation[dart]?.getD 0
  ((dart/2,if dart%2=0 then 0 else 3),(next/2,if next%2=0 then 2 else 1))

def wires (m : Nat) (rotation : List Nat) : List Wire :=
  (List.range (m*2)).map (wireRecord rotation)

def compile (m n : Nat) (rotation : List Nat) : List (Nat × Nat) :=
  EncodedChainTable.compile m n (wires m rotation)
end EncodedMedialTable
