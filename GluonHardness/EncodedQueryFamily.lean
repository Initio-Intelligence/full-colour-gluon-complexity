import GluonHardness.EncodedSeedSchedule
import GluonHardness.EncodedPhysicalQuery

/-! A literal finite array of all momentum queries, including parent compilation
and both bounded legal-node scans. -/
namespace EncodedQueryFamily
open EncodedParentCoordinates EncodedSeedSchedule
abbrev Input := ((Nat × Nat) × List (Nat × Nat)) × (Nat × Nat)
abbrev GridInput := ((List Nat × List Nat) × Nat) × (Nat × Nat)

def row (x : GridInput) (j : Nat) : List SharedPhysicalQuery.Query :=
  (innerNodes x.1.1.1 x.1.1.2 x.1.2 (j : Int)).map (fun (s : Nat) =>
    EncodedPhysicalQuery.compile ((x.1.1,(x.1.2,((j : Int),(s : Int)))),x.2))

def grid (x : GridInput) : List (List SharedPhysicalQuery.Query) :=
  (outerNodes x.1.1.1 x.1.1.2 x.1.2).map (row x)

def prepare (x : Input) : GridInput :=
  (((parentZ x.1.1.1 x.1.1.2 x.1.2,parentW x.1.1.1 x.1.1.2 x.1.2),
    x.1.1.1+(4+x.1.1.1)*x.1.1.2+x.1.2.length),x.2)

def compile (x : Input) : List (List SharedPhysicalQuery.Query) := grid (prepare x)
end EncodedQueryFamily
