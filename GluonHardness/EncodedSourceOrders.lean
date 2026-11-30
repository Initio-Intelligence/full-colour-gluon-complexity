import GluonHardness.SATIncidenceRibbonSource
import GluonHardness.CNFOrderedRuntime

/-! Executable variable/clause order extraction from the literal source graph's
numbered rotation table. Occurrence positions distinguish repeated literals. -/
namespace SourceCountingReduction.EncodedSourceOrders
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

def edge (φ : CNF Nat) (c p : Nat) : Nat :=
  (Cslib.Logic.PL.occurrences φ).idxOf (c,p,(φ.getD c []).getD p (0,false))

def successor (φ : CNF Nat) (rotation : List Nat) (o s : Nat) : Occurrence Nat :=
  (Cslib.Logic.PL.occurrences φ).getD
    (rotation.getD (2*edge φ (o/3) (o%3)+s) 0 / 2) (0,0,(0,false))

def next (φ : CNF Nat) (rotation : List Nat) (o : Nat) : Nat :=
  let q := successor φ rotation o 1
  3*q.1+q.2.1

def reversedAt (φ : CNF Nat) (rotation : List Nat) (c : Nat) : Bool :=
  decide ((successor φ rotation (3*c) 0).2.1=2)

def variableTable (φ : CNF Nat) (rotation : List Nat) : List Nat :=
  (List.range (φ.length*3)).map (next φ rotation)

def reversals (φ : CNF Nat) (rotation : List Nat) : List Bool :=
  (List.range φ.length).map (reversedAt φ rotation)

def compile (φ : CNF Nat) (rotation : List Nat) : List Nat × List Bool :=
  (variableTable φ rotation,reversals φ rotation)

abbrev inputEncoding := encPair encCNF (encList encUnary)

@[fun_prop] theorem occurrences_polytime : ComputableInPolyTime Cslib.Logic.PL.occurrences
    encCNF (encList (encOccurrence encNat)) := computableInPolyTime_occurrences encNat

@[fun_prop] theorem edge_polytime : ComputableInPolyTime
    (fun p : CNF Nat × (Nat × Nat)=>edge p.1 p.2.1 p.2.2)
    (encPair encCNF (encPair encUnary encUnary)) encUnary := by
  unfold edge
  fun_prop

@[fun_prop] theorem successor_polytime : ComputableInPolyTime
    (fun p : (CNF Nat × List Nat) × (Nat × Nat)=>successor p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair inputEncoding (encPair encUnary encUnary)) (encOccurrence encNat) := by
  unfold successor
  fun_prop

attribute [local irreducible] edge successor

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem next_polytime : ComputableInPolyTime
    (fun p : (CNF Nat × List Nat) × Nat=>next p.1.1 p.1.2 p.2)
    (encPair inputEncoding encUnary) encUnary := by
  have hf : ComputableInPolyTime (fun q : Occurrence Nat=>3*q.1+q.2.1)
      (encOccurrence encNat) encUnary := by unfold encOccurrence; fun_prop
  exact hf.comp (successor_polytime.comp (show ComputableInPolyTime
    (fun p : (CNF Nat × List Nat) × Nat=>(p.1,(p.2,1)))
    (encPair inputEncoding encUnary) (encPair inputEncoding (encPair encUnary encUnary)) by fun_prop))

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem reversedAt_polytime : ComputableInPolyTime
    (fun p : (CNF Nat × List Nat) × Nat=>reversedAt p.1.1 p.1.2 p.2)
    (encPair inputEncoding encUnary) encBool := by
  have hf : ComputableInPolyTime (fun q : Occurrence Nat=>decide (q.2.1=2))
      (encOccurrence encNat) encBool := by unfold encOccurrence; fun_prop
  exact hf.comp (successor_polytime.comp (show ComputableInPolyTime
    (fun p : (CNF Nat × List Nat) × Nat=>(p.1,(3*p.2,0)))
    (encPair inputEncoding encUnary) (encPair inputEncoding (encPair encUnary encUnary)) by fun_prop))

@[fun_prop] theorem variableTable_polytime : ComputableInPolyTime
    (fun p : CNF Nat × List Nat=>variableTable p.1 p.2)
    inputEncoding (encList encUnary) := by
  unfold variableTable
  apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · exact next_polytime

@[fun_prop] theorem reversals_polytime : ComputableInPolyTime
    (fun p : CNF Nat × List Nat=>reversals p.1 p.2)
    inputEncoding (encList encBool) := by
  unfold reversals
  apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · exact reversedAt_polytime

@[fun_prop] theorem compile_polytime : ComputableInPolyTime
    (fun p : CNF Nat × List Nat=>compile p.1 p.2)
    inputEncoding (encPair (encList encUnary) (encList encBool)) := by
  unfold compile
  exact variableTable_polytime.prod reversals_polytime

#print axioms compile_polytime
end SourceCountingReduction.EncodedSourceOrders
