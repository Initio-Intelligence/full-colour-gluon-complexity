import GluonHardness.EncodedCurrentDenominator

/-! Finite trailing-term extraction from actual hierarchy coefficient data. -/
namespace EncodedCurrentTrailing
open EncodedParentCoordinates EncodedCurrentDenominator

def termCoefficient (ts : List (Int × Nat)) (d : Nat) : Int :=
  (ts.map (fun t => if t.2=d then t.1 else 0)).sum

def coordinateCoefficient (parents : List Nat) (a d : Nat) : Gaussian :=
  (termCoefficient (realTerms parents a) d,termCoefficient (imagTerms parents a) d)

def differenceCoefficient (parents : List Nat) (k i d : Nat) : Gaussian :=
  EncodedCurrentDenominator.sub (coordinateCoefficient parents (4+k) d) (coordinateCoefficient parents i d)

def factorOrder (parents : List Nat) (k i : Nat) : Nat :=
  ((List.range (k+2)).find? (fun d => decide (differenceCoefficient parents k i d≠(0,0)))).getD 0

def factorLeading (parents : List Nat) (k i : Nat) : Gaussian :=
  differenceCoefficient parents k i (factorOrder parents k i)

def commonOrder (pz pw : List Nat) (n : Nat) : Nat :=
  ((pairs n).map (fun ki => factorOrder pz ki.1 ki.2+factorOrder pw ki.1 ki.2)).sum

def commonLeading (pz pw : List Nat) (n : Nat) : Gaussian :=
  product ((pairs n).map (fun ki => EncodedCurrentDenominator.mul (factorLeading pz ki.1 ki.2)
    (conj (factorLeading pw ki.1 ki.2))))

def residualOrder (pz pw : List Nat) (n : Nat) : Nat := commonOrder pz pw n-n*(n+1)

def recoveryScale (pz pw : List Nat) (n : Nat) : GaussianFraction :=
  let c := commonLeading pz pw n
  let a := (List.replicate n (2 : Int)).prod
  let D := normSq c
  ((a*c.1,D),(-a*c.2,D))

def extractionData (pz pw : List Nat) (n : Nat) : Nat × GaussianFraction :=
  (residualOrder pz pw n,recoveryScale pz pw n)

#print axioms extractionData
end EncodedCurrentTrailing
