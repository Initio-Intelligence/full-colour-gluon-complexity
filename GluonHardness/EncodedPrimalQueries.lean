import GluonHardness.EncodedMedialTable
import GluonHardness.EncodedQueryFamily
import GluonHardness.EncodedHistogramEnumeration

/-! Uniform graph-query parameters and the literal array of all physical queries.
All numeric inputs and guard outputs use natural numbers; runtime encodings are unary. -/
namespace EncodedPrimalQueries
abbrev Input := Nat × List Nat

def queryCount (m : Nat) : Nat := (EncodedHistogramEnumeration.indices m).length

def scaleBits (m : Nat) : Nat := 6*m*(m+1)^4
def wordPrecision (m : Nat) : Nat :=
  (2*(m+1)^4+(9*m+1)*((m+1)^4)^2)+3*m+1+scaleBits m+3*scaleBits m+2

def sites (m i : Nat) : Nat := (m*(i+1))*6
def mixingGuard (r length : Nat) : Nat := (6*r+4)*length+16*r+2

def outerCount (n : Nat) : Nat := 2*(4+n)*n*(n+1)+1
def innerCount (n : Nat) : Nat := 2*(4+n)*n+1
def interpolationGuard (n count bound : Nat) : Nat := n+count+bound+(count+2)*count
def coordinateGuard (n J B : Nat) : Nat := n+2+n*(J+1)+(B+1)
def totalGuard (n : Nat) : Nat :=
  interpolationGuard n (outerCount n) ((n+2+n*(2*outerCount n+1))*(2*n*(4+n)))+
  interpolationGuard 0 (innerCount n)
    (coordinateGuard n (2*outerCount n) (2*innerCount n)*(2*n*(4+n)))
def directionBits (n : Nat) : Nat := 2*coordinateGuard n (2*outerCount n) (2*innerCount n)+3

def softGuard (n : Nat) : Nat :=
  totalGuard n+1+(388*n^2+144*n*directionBits n+3728*n+541*directionBits n+8418)
def oracleGuard (n : Nat) : Nat :=
  totalGuard n+1+(388*n^2+144*n*directionBits n+3690*n+528*directionBits n+8286)

def word (x : Input) (i : Nat) : List (Nat × Nat) := EncodedMedialTable.compile x.1 i x.2

def mix (x : Input) (i : Nat) : Nat :=
  wordPrecision x.1+mixingGuard (sites x.1 i) (word x i).length

def emissions (x : Input) (i : Nat) : Nat :=
  sites x.1 i-4+sites x.1 i*mix x i+(word x i).length

def energy (x : Input) (i : Nat) : Nat := wordPrecision x.1+softGuard (emissions x i)
def precision (x : Input) (i : Nat) : Nat := wordPrecision x.1+oracleGuard (emissions x i)

def parameters (x : Input) (i : Nat) : EncodedQueryFamily.Input :=
  (((sites x.1 i-4,mix x i),word x i),(energy x i,precision x i))

def family (x : Input) (i : Nat) : List (List SharedPhysicalQuery.Query) :=
  EncodedQueryFamily.compile (parameters x i)

def compile (x : Input) : List (List (List SharedPhysicalQuery.Query)) :=
  (List.range (queryCount x.1)).map (family x)
end EncodedPrimalQueries
