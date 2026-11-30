import GluonHardness.EncodedRibbonReindex
import GluonHardness.CNFOrderedRibbonCompiler
import GluonHardness.CNFOrderedRuntime

/-! Executable rotation table for the literal ordered-CNF graph: explicit
auxiliary rotations, retained edge matching, then bounded first-return reindex.
Every parallel edge is identified by its compiler key, never by endpoints alone. -/
set_option maxHeartbeats 1000000
namespace SourceCountingReduction.EncodedCNFRibbon
open EncodedCNFIndependent CNFIndependentRuntime Turing.MultiTapeTM

def rawRotate (os : List Occurrence) (next clauses : List Nat) (i : Nat) : Nat :=
  let o := i/8
  let sign := (os.getD o (0,(0,false))).2.2
  let p := next.getD o 0
  [8*next.idxOf o+3,
    8*o+(if sign then 2 else 4),8*o+1,
    8*p+(if (os.getD p (0,(0,false))).2.2 then 4 else 0),
    8*o+(if sign then 0 else 2),8*o+6,
    8*clauses.idxOf o+7,8*clauses.getD o 0+5].getD (i%8) 0

def rawTable (os : List Occurrence) (next clauses : List Nat) : List Nat :=
  (List.range (os.length*8)).map (rawRotate os next clauses)

def rawKey (clauses : List Nat) (e : Nat) : Nat × Nat :=
  let o := e/4
  if e%4=3 then (min o (clauses.getD o 0),max o (clauses.getD o 0)+3) else (o,e%4)

def retained (clauses : List Nat) (e : Nat) : Bool :=
  let o := e/4
  let p := clauses.getD o 0
  decide (e%4≠3 ∨ (p≠o ∧ (clauses.getD p 0≠o ∨ o<p)))

def reverse (clauses : List Nat) (e : Nat) : Bool :=
  decide (e%4=2 ∨ (e%4=3 ∧ clauses.getD (e/4) 0<e/4))

def edgeCoordinate (O : Nat) (clauses : List Nat) (key : Nat × Nat) : Nat :=
  (((List.range (O*4)).find? (fun e=>retained clauses e && decide (rawKey clauses e=key))).getD 0)

def coordinates (os : List Occurrence) (clauses : List Nat) : List Nat :=
  let keys := CNFOrderedRibbonCompiler.keys os
  (List.range (keys.length*2)).map (fun d=>
    let e := edgeCoordinate os.length clauses (keys.getD (d/2) (0,0))
    2*e+(if reverse clauses e then 1-d%2 else d%2))

def compile (os : List Occurrence) (next clauses : List Nat) : List Nat :=
  EncodedRibbonReindex.compile (rawTable os next clauses) (coordinates os clauses)

abbrev inputEncoding := encPair occurrencesEncoding (encPair (encList encUnary) (encList encUnary))
abbrev auxiliaryEncoding := encPair occurrencesEncoding (encList encUnary)

@[fun_prop] theorem rawRotate_polytime : ComputableInPolyTime
    (fun p : (List Occurrence × (List Nat × List Nat)) × Nat=>rawRotate p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair inputEncoding encUnary) encUnary := by
  unfold rawRotate
  fun_prop

@[fun_prop] theorem rawTable_polytime : ComputableInPolyTime
    (fun p : List Occurrence × (List Nat × List Nat)=>rawTable p.1 p.2.1 p.2.2)
    inputEncoding (encList encUnary) := by
  unfold rawTable
  apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · exact rawRotate_polytime

@[fun_prop] theorem rawKey_polytime : ComputableInPolyTime
    (fun p : List Nat × Nat=>rawKey p.1 p.2) (encPair (encList encUnary) encUnary)
    (encPair encUnary encUnary) := by unfold rawKey; fun_prop

@[fun_prop] theorem retained_polytime : ComputableInPolyTime
    (fun p : List Nat × Nat=>retained p.1 p.2) (encPair (encList encUnary) encUnary)
    encBool := by unfold retained; fun_prop

@[fun_prop] theorem reverse_polytime : ComputableInPolyTime
    (fun p : List Nat × Nat=>reverse p.1 p.2) (encPair (encList encUnary) encUnary)
    encBool := by unfold reverse; fun_prop

@[fun_prop] theorem edgeCoordinate_polytime : ComputableInPolyTime
    (fun p : (Nat × List Nat) × (Nat × Nat)=>edgeCoordinate p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary (encList encUnary)) (encPair encUnary encUnary)) encUnary := by
  unfold edgeCoordinate
  fun_prop

@[fun_prop] theorem keys_polytime : ComputableInPolyTime CNFOrderedRibbonCompiler.keys
    occurrencesEncoding (encList (encPair encUnary encUnary)) := by
  unfold CNFOrderedRibbonCompiler.keys CNFOrderedRibbonCompiler.keyTags
  fun_prop

attribute [local irreducible] edgeCoordinate CNFOrderedRibbonCompiler.keys

@[fun_prop] theorem coordinates_polytime : ComputableInPolyTime
    (fun p : List Occurrence × List Nat=>coordinates p.1 p.2)
    auxiliaryEncoding (encList encUnary) := by
  unfold coordinates
  dsimp only
  apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · have he : ComputableInPolyTime
        (fun p : (List Occurrence × List Nat) × Nat=>edgeCoordinate p.1.1.length p.1.2
          ((CNFOrderedRibbonCompiler.keys p.1.1).getD (p.2/2) (0,0)))
        (encPair auxiliaryEncoding encUnary) encUnary := by
      have hN : ComputableInPolyTime (fun p : (List Occurrence × List Nat) × Nat=>p.1.1.length)
          (encPair auxiliaryEncoding encUnary) encUnary := by fun_prop
      have hC : ComputableInPolyTime (fun p : (List Occurrence × List Nat) × Nat=>p.1.2)
          (encPair auxiliaryEncoding encUnary) (encList encUnary) := by fun_prop
      have hK : ComputableInPolyTime
          (fun p : (List Occurrence × List Nat) × Nat=>(CNFOrderedRibbonCompiler.keys p.1.1).getD (p.2/2) (0,0))
          (encPair auxiliaryEncoding encUnary) (encPair encUnary encUnary) := by
        apply ComputableInPolyTime.listGetDWithInput
        · exact keys_polytime.comp (by fun_prop)
        · fun_prop
      exact edgeCoordinate_polytime.comp ((hN.prod hC).prod hK)
    fun_prop

@[fun_prop] theorem compile_polytime : ComputableInPolyTime
    (fun p : List Occurrence × (List Nat × List Nat)=>compile p.1 p.2.1 p.2.2)
    inputEncoding (encList encUnary) := by
  unfold compile
  fun_prop

#print axioms compile_polytime
end SourceCountingReduction.EncodedCNFRibbon
