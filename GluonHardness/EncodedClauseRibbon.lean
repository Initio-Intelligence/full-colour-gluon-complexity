import GluonHardness.CNFOrderedRuntime
import GluonHardness.CNFOrderedRibbonCompilerSource

/-! Executable clause-substitution successor table. The literal nine-position
orientation table is inverted by list index lookup; malformed inputs remain
ordinary total list programs. This does not change the graph compiler. -/
namespace SourceCountingReduction.EncodedClauseRibbon
open Turing.MultiTapeTM

def localEncoding (reversed : Bool) : List Nat :=
  if reversed then [0,3,8,1,5,4,2,7,6] else [0,8,3,1,4,5,2,6,7]

def encoding (reversed : List Bool) : List Nat :=
  (List.range reversed.length).flatMap (fun c=>
    (localEncoding (reversed.getD c false)).map (fun k=>9*c+k))

def fan (source : List Nat) (i : Nat) : Nat :=
  if i%3=0 then i+1 else if i%3=1 then 3*source.getD (i/3) 0+2 else i-2

def compile (source : List Nat) (reversed : List Bool) : List Nat :=
  let es := encoding reversed
  (List.range es.length).map (fun i=>es.getD (fan source (es.idxOf i)) 0)

abbrev inputEncoding := encPair (encList encUnary) (encList encBool)

@[fun_prop] theorem localEncoding_polytime :
    ComputableInPolyTime localEncoding encBool (encList encUnary) := by
  unfold localEncoding
  fun_prop

@[fun_prop] theorem encoding_polytime :
    ComputableInPolyTime encoding (encList encBool) (encList encUnary) := by
  unfold encoding
  fun_prop

@[fun_prop] theorem fan_polytime :
    ComputableInPolyTime (fun p : List Nat × Nat=>fan p.1 p.2)
      (encPair (encList encUnary) encUnary) encUnary := by
  unfold fan
  fun_prop

@[fun_prop] theorem compile_polytime :
    ComputableInPolyTime (fun p : List Nat × List Bool=>compile p.1 p.2)
      inputEncoding (encList encUnary) := by
  unfold compile
  fun_prop

#print axioms compile_polytime
end SourceCountingReduction.EncodedClauseRibbon
