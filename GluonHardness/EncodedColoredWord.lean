import Mathlib.Data.List.FinRange

/-! Executable three-layer words from explicit labeled endpoint tables. -/
namespace EncodedColoredWord

abbrev Edge := Nat × (Nat × Nat)

def layer (edges : List Edge) (j : Nat) : List (Nat × Nat) :=
  (edges.filter (fun e => decide (e.1=j))).map Prod.snd

def compile (edges : List Edge) : List (Nat × Nat) :=
  (layer edges 0 ++ layer edges 1) ++ layer edges 2

end EncodedColoredWord
