import GluonHardness.EncodedColoredWord

/-! Explicit endpoint-table substitution of the six-vertex cubic ladder. -/
namespace EncodedGadgetTable

abbrev Port := Nat × Nat
abbrev Wire := Port × Port

def internalLabel (j : Nat) : Nat := [1,1,0,0,1,2,0][j]?.getD 0
def internalLeft (j : Nat) : Nat := [2,3,0,1,0,2,4][j]?.getD 0
def internalRight (j : Nat) : Nat := [4,5,2,3,1,3,5][j]?.getD 0
def boundaryVertex (p : Nat) : Nat := [0,4,1,5][p]?.getD 0

def boundaryEnd (p : Port) : Nat := 6*p.1+boundaryVertex p.2

def expandRecord (m : Nat) (wires : List Wire) (edge : Nat) : EncodedColoredWord.Edge :=
  if edge<m*7 then
    (internalLabel (edge%7),
      (6*(edge/7)+internalLeft (edge%7),6*(edge/7)+internalRight (edge%7)))
  else
    let w := wires[edge-m*7]?.getD ((0,0),(0,0))
    (2,(boundaryEnd w.1,boundaryEnd w.2))

def expand (m : Nat) (wires : List Wire) : List EncodedColoredWord.Edge :=
  (List.range (m*7+wires.length)).map (expandRecord m wires)

def compile (m : Nat) (wires : List Wire) : List (Nat × Nat) :=
  EncodedColoredWord.compile (expand m wires)

end EncodedGadgetTable
