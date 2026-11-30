import Mathlib.Data.List.Range
import Mathlib.Data.List.Defs

/-! Total finite-list coalition compiler. Correctness for certified cubic
incidence arrays is a separate obligation. Indices are intended in unary. -/
namespace EncodedCoalition
abbrev Pair := Nat × Nat
abbrev Edge := Pair × Nat
abbrev Input := (Nat × Nat) × List Pair
abbrev Output := Nat × (List Pair × (List Nat × List Nat))

def alpha : List Edge :=
  [((0,1),3),((1,2),3),((2,3),3),((3,0),3),((3,4),3),((4,5),3),
   ((0,2),4),((1,3),4),((3,5),4),((0,4),5),((1,5),5)]
def beta : List Edge := alpha++[((0,1),6),((4,5),6)]
def piece (ns : List Nat) (es : List Edge) : List Edge :=
  es.map (fun e => ((ns.getD e.1.1 0,ns.getD e.1.2 0),e.2))
def chain : List Edge :=
  piece [0,1,8,9,2,3] beta++piece [2,3,10,11,4,5] alpha++piece [4,5,12,13,6,7] beta

def wheel (v : Nat) : List Edge :=
  (List.range 6).map (fun i => ((v*7,v*7+i+1),0))++
  (List.range 6).map (fun i => ((v*7+i+1,v*7+(i+1)%6+1),2))++[((v*7,v*7+1),1)]
def corner (p : Nat) : Nat := 2*p+1

def edgeNodes (x : Input) (j : Nat) : List Nat :=
  let l := x.2.getD (2*j) (0,0)
  let r := x.2.getD (2*j+1) (0,0)
  let t := x.1.1*7+j*10
  [l.1*7+corner l.2,l.1*7+corner ((l.2+1)%3),t,t+1,t+2,t+3,
   r.1*7+corner ((r.2+1)%3),r.1*7+corner r.2,t+4,t+5,t+6,t+7,t+8,t+9]

def edges (x : Input) : List Edge :=
  ((List.range x.1.1).map wheel).flatten++
  ((List.range x.1.2).map (fun j => piece (edgeNodes x j) chain)).flatten

def wheelNext : List Nat :=
  [2,25,4,13,6,15,8,17,10,19,24,21,1,14,3,16,5,18,7,20,9,22,11,12,0,23]
def chainPrev : List Nat :=
  [22,2,14,13,3,6,8,12,16,19,24,27,0,4,20,5,15,25,7,44,23,17,18,1,9,11,10,28,40,39,29,32,34,38,42,45,35,71,26,30,46,31,41,37,33,66,21,43,70,50,62,61,51,54,56,60,64,67,72,69,48,52,68,53,63,73,55,58,47,65,36,49,57,59]
def wheelCode (p : Nat) : Nat := [23,15,19].getD p 0
def frontCode (s : Nat) : Nat := if s=0 then 22 else 59
def backCode (s : Nat) : Nat := if s=0 then 20 else 67

def baseRotation (N d : Nat) : Nat :=
  if d<26*N then (d/26)*26+wheelNext.getD (d%26) 0
  else 26*N+((d-26*N)/74)*74+chainPrev.getD ((d-26*N)%74) 0

def spliceWheel (x : Input) (v p : Nat) : Nat :=
  let d := x.2.idxOf (v,(p+2)%3)
  26*x.1.1+(d/2)*74+backCode (d%2)
def spliceFront (x : Input) (j s : Nat) : Nat :=
  let vp := x.2.getD (2*j+s) (0,0)
  vp.1*26+wheelCode vp.2
def spliceBack (x : Input) (j s : Nat) : Nat :=
  let vp := x.2.getD (2*j+s) (0,0)
  let d := x.2.idxOf (vp.1,(vp.2+1)%3)
  26*x.1.1+(d/2)*74+frontCode (d%2)
def splice (x : Input) (d : Nat) : Nat :=
  if d<26*x.1.1 then
    let v := d/26
    let i := d%26
    if i=23 then spliceWheel x v 0 else if i=15 then spliceWheel x v 1
    else if i=19 then spliceWheel x v 2 else d
  else
    let j := (d-26*x.1.1)/74
    let i := (d-26*x.1.1)%74
    if i=22 then spliceFront x j 0 else if i=59 then spliceFront x j 1
    else if i=20 then spliceBack x j 0 else if i=67 then spliceBack x j 1 else d

def rotationTable (x : Input) : List Nat :=
  (List.range (26*x.1.1+74*x.1.2)).map (fun d => baseRotation x.1.1 (splice x d))
def compile (x : Input) : Output :=
  (7*x.1.1+10*x.1.2,((edges x).map Prod.fst,((edges x).map Prod.snd,rotationTable x)))
end EncodedCoalition
