import GluonHardness.EncodedCountingGlobalGraph
import GluonHardness.EncodedCountingColorMixerStripArithmetic

/-! Literal numeric global rotation program. Local patch inverses are found by
linear search in the explicitly emitted permutation tables. The supported
global splice uses the actual source incidence array and its inverse lookup. -/
namespace EncodedCountingGlobalRotation
open EncodedCountingColorMixerStripArithmetic
abbrev Input := EncodedCountingGlobalGraph.Input
abbrev inputEncoding := EncodedCountingGlobalGraph.inputEncoding

def chainTable : List Nat := List.ofFn (fun d : Fin 74=>
  (finProdFinEquiv (CoalitionRibbonTiles.Chain.rotation (finProdFinEquiv.symm d))).val)
def wheelTable : List Nat := List.ofFn (fun d : Fin 110=>(CountingWheelGraph.nextTable d).val)
def stripSize (n : Nat) : Nat := 32*(n+1)
def leftSize (n : Nat) : Nat := 74+stripSize n
def longSize (n : Nat) : Nat := leftSize n+stripSize n
def stripPrev (n d : Nat) : Nat := (EncodedCountingColorMixerStrip.rotation n).idxOf d

def leftNext (n d : Nat) : Nat :=
  swapNumber 22 (74+EncodedCountingColorMixerStrip.next n (32*n+19))
    (swapNumber (chainTable.getD 23 0) (74+(32*n+18))
      (if d<74 then chainTable.getD d 0 else 74+EncodedCountingColorMixerStrip.next n (d-74)))

def longNext (n d : Nat) : Nat :=
  swapNumber 59 (leftSize n+stripPrev n (32*n+18))
    (swapNumber (leftNext n 58) (leftSize n+(32*n+19))
      (if d<leftSize n then leftNext n d else leftSize n+stripPrev n (d-leftSize n)))

def longTable (n : Nat) : List Nat := (List.range (longSize n)).map (longNext n)
def longPrev (n d : Nat) : Nat := (longTable n).idxOf d

def globalize (x : Input) (e d : Nat) : Nat :=
  let L := stripSize (2*x.2-1)
  if d<74 then 110*x.1.1.1+74*e+d else
    110*x.1.1.1+74*x.1.1.2+(2*e+(d-74)/L)*L+(d-74)%L

def baseNext (x : Input) (d : Nat) : Nat :=
  let n := 2*x.2-1
  let L := stripSize n
  if d<110*x.1.1.1 then (d/110)*110+wheelTable.getD (d%110) 0 else
  if d<110*x.1.1.1+74*x.1.1.2 then
    let j := d-110*x.1.1.1
    globalize x (j/74) (longPrev n (j%74))
  else
    let j := d-(110*x.1.1.1+74*x.1.1.2)
    let p := j/L
    globalize x (p/2) (longPrev n (74+(p%2)*L+j%L))

def front (x : Input) (d : Nat) : Nat :=
  globalize x (d/2) (if d%2=0 then 74 else leftSize (2*x.2-1)+1)
def back (x : Input) (d : Nat) : Nat :=
  globalize x (d/2) (longNext (2*x.2-1)
    (if d%2=0 then 75 else leftSize (2*x.2-1)))
def wheelCut : List Nat := [107,103,105]
def cutCode (x : Input) (q : Nat) : Nat :=
  if q<3*x.1.1.1 then (q/3)*110+wheelCut.getD (q%3) 0 else
  if q<3*x.1.1.1+2*x.1.1.2 then front x (q-3*x.1.1.1)
  else back x (q-(3*x.1.1.1+2*x.1.1.2))
def cutCodes (x : Input) : List Nat :=
  (List.range (3*x.1.1.1+4*x.1.1.2)).map (cutCode x)

def coarseInverse (x : Input) (q : Nat) : Nat :=
  if q<3*x.1.1.1 then
    3*x.1.1.1+2*x.1.1.2+x.1.2.idxOf (q/3,(q%3+2)%3)
  else if q<3*x.1.1.1+2*x.1.1.2 then
    let vp := x.1.2.getD (q-3*x.1.1.1) (0,0)
    3*vp.1+vp.2
  else
    let vp := x.1.2.getD (q-(3*x.1.1.1+2*x.1.1.2)) (0,0)
    3*x.1.1.1+x.1.2.idxOf (vp.1,(vp.2+1)%3)

def spliceInverse (x : Input) (d : Nat) : Nat :=
  let codes := cutCodes x
  let q := codes.idxOf d
  if q<codes.length then codes.getD (coarseInverse x q) 0 else d

def compile (x : Input) : List Nat :=
  (List.range (2*EncodedCountingGlobalGraph.edgeCount x)).map (fun d=>baseNext x (spliceInverse x d))

end EncodedCountingGlobalRotation
