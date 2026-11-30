import GluonHardness.CNFIndependentRuntime

/-! Total native strip program. The parameter n denotes n+1 two-NOT blocks.
All output numbers use binary encodings; the strip-length input is unary. -/
namespace EncodedCountingColorMixerStrip
open Turing.MultiTapeTM Cslib.Complexity
abbrev Edge := Nat × Nat
abbrev Output := Nat × (List Edge × (List Nat × (List Nat × (Nat × Nat))))

def leftTable : List Nat := [0,0,0,0,1,2,3,4,2,2,2,2,0,5,6,7]
def rightTable : List Nat := [1,2,3,4,2,3,4,1,0,5,6,7,5,6,7,0]
def nextTable : List Nat := [6,8,17,10,2,12,4,14,15,18,9,5,11,7,13,1,3,31,20,25,22,27,16,29,0,26,19,28,21,30,23,24]
def classTable : List Nat := [0,0,0,0,2,2,2,2,0,0,0,0,2,2,2,2]

def vertex (block localVertex : Nat) : Nat :=
  if block=0 then localVertex else
    if localVertex=0 then 6*block-1 else if localVertex=1 then 6*block-4 else 6*block+localVertex

def edge (i : Nat) : Edge :=
  (vertex (i/16) (leftTable.getD (i%16) 0),vertex (i/16) (rightTable.getD (i%16) 0))

def next (n d : Nat) : Nat :=
  let k := d/32
  let j := d%32
  if j=1 ∧ k≠0 then 32*(k-1)+18 else
  if j=24 ∧ k≠0 then 32*(k-1)+25 else
  if j=9 ∧ k<n then 32*(k+1)+8 else
  if j=19 ∧ k<n then 32*(k+1) else 32*k+nextTable.getD j 0

def edges (n : Nat) : List Edge := (List.range (16*(n+1))).map edge
def rotation (n : Nat) : List Nat := (List.range (32*(n+1))).map (next n)
def classes (n : Nat) : List Nat := (List.range (16*(n+1))).map (fun i=>classTable.getD (i%16) 0)
def terminals (n : Nat) : Nat × Nat := (1,32*n+19)
def compile (n : Nat) : Output := (8+6*n,(edges n,(rotation n,(classes n,terminals n))))

abbrev edgeEncoding := encPair encNat encNat
abbrev outputEncoding := encPair encNat (encPair (encList edgeEncoding)
  (encPair (encList encNat) (encPair (encList encNat) (encPair encNat encNat))))
set_option maxHeartbeats 800000

@[fun_prop] theorem vertex_unary_polytime : ComputableInPolyTime
    (fun x : Nat × Nat=>vertex x.1 x.2) (encPair encUnary encUnary) encUnary := by
  unfold vertex
  fun_prop

@[fun_prop] theorem edge_unary_polytime : ComputableInPolyTime edge encUnary (encPair encUnary encUnary) := by
  unfold edge
  fun_prop

@[fun_prop] theorem next_unary_polytime : ComputableInPolyTime
    (fun x : Nat × Nat=>next x.1 x.2) (encPair encUnary encUnary) encUnary := by
  unfold next
  fun_prop

@[fun_prop] theorem edge_polytime : ComputableInPolyTime edge encUnary edgeEncoding :=
  (ComputableInPolyTime.unary_to_binary.comp (show ComputableInPolyTime
    (fun i=> (edge i).1) encUnary encUnary by fun_prop)).pair
  (ComputableInPolyTime.unary_to_binary.comp (show ComputableInPolyTime
    (fun i=> (edge i).2) encUnary encUnary by fun_prop))

@[fun_prop] theorem next_polytime : ComputableInPolyTime
    (fun x : Nat × Nat=>next x.1 x.2) (encPair encUnary encUnary) encNat :=
  ComputableInPolyTime.unary_to_binary.comp next_unary_polytime

@[fun_prop] theorem edges_polytime : ComputableInPolyTime edges encUnary (encList edgeEncoding) := by
  unfold edges
  fun_prop

@[fun_prop] theorem rotation_polytime : ComputableInPolyTime rotation encUnary (encList encNat) := by
  unfold rotation
  apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · exact next_polytime

@[fun_prop] theorem classes_polytime : ComputableInPolyTime classes encUnary (encList encNat) := by
  unfold classes
  apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · exact ComputableInPolyTime.unary_to_binary.comp (show ComputableInPolyTime
      (fun x : Nat × Nat=>classTable.getD (x.2%16) 0) (encPair encUnary encUnary) encUnary by fun_prop)

@[fun_prop] theorem terminals_polytime : ComputableInPolyTime terminals encUnary (encPair encNat encNat) :=
  (show ComputableInPolyTime (fun _ : Nat=>1) encUnary encNat by fun_prop).pair
  (ComputableInPolyTime.unary_to_binary.comp (show ComputableInPolyTime
    (fun n=>32*n+19) encUnary encUnary by fun_prop))

@[fun_prop] theorem compile_polytime : ComputableInPolyTime compile encUnary outputEncoding := by
  have ht : ComputableInPolyTime (fun n=>(classes n,terminals n)) encUnary
      (encPair (encList encNat) (encPair encNat encNat)) := classes_polytime.pair terminals_polytime
  have hr : ComputableInPolyTime (fun n=>(rotation n,(classes n,terminals n))) encUnary
      (encPair (encList encNat) (encPair (encList encNat) (encPair encNat encNat))) := rotation_polytime.pair ht
  have he : ComputableInPolyTime (fun n=>(edges n,(rotation n,(classes n,terminals n)))) encUnary
      (encPair (encList edgeEncoding) (encPair (encList encNat) (encPair (encList encNat) (encPair encNat encNat)))) := edges_polytime.pair hr
  exact (ComputableInPolyTime.unary_to_binary.comp (show ComputableInPolyTime
    (fun n=>8+6*n) encUnary encUnary by fun_prop)).pair he

#print axioms compile_polytime
end EncodedCountingColorMixerStrip
