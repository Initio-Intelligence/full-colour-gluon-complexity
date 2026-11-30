import GluonHardness.EncodedGadgetTable
/-! Executable wiring table for a chain of six-vertex gadgets at every site. -/
namespace EncodedChainTable
open EncodedGadgetTable

def boundaryPort (n : Nat) (p : Port) : Port :=
  ((n+1)*p.1 + (if p.2<2 then 0 else n),p.2)

def chainRecord (m n : Nat) (wires : List Wire) (edge : Nat) : Wire :=
  if edge<m*(n*2) then
    let site := edge/(n*2)
    let localEdge := edge%(n*2)
    let layer := localEdge/2
    let leg := localEdge%2
    (((n+1)*site+layer,leg+2),((n+1)*site+layer+1,leg))
  else
    let w := wires[edge-m*(n*2)]?.getD ((0,0),(0,0))
    (boundaryPort n w.1,boundaryPort n w.2)

def chain (m n : Nat) (wires : List Wire) : List Wire :=
  (List.range (m*(n*2)+wires.length)).map (chainRecord m n wires)

def compile (m n : Nat) (wires : List Wire) : List (Nat × Nat) :=
  EncodedGadgetTable.compile (m*(n+1)) (chain m n wires)
end EncodedChainTable
