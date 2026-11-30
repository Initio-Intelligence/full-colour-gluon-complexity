import GluonHardness.EncodedClauseRibbonCorrect

namespace SourceCountingReduction.EncodedClauseOrder
open Turing.MultiTapeTM

def step (reversed : Bool) (p : Nat) : Nat :=
  if reversed then (p+2)%3 else (p+1)%3

def fan (reversed : List Bool) (i : Nat) : Nat :=
  let c := i/9
  let p := i%9/3
  let b := reversed.getD c false
  if i%3=0 then 9*c+3*step b p else
  if i%3=1 then 9*c+3*step (!b) p+2 else 9*c+3*step b p+1

def compile (reversed : List Bool) : List Nat :=
  let es := EncodedClauseRibbon.encoding reversed
  (List.range es.length).map (fun i=>es.getD (fan reversed (es.idxOf i)) 0)

@[fun_prop] theorem step_polytime :
    ComputableInPolyTime (fun p : Bool × Nat=>step p.1 p.2) (encPair encBool encUnary) encUnary := by
  unfold step
  fun_prop

@[fun_prop] theorem fan_polytime :
    ComputableInPolyTime (fun p : List Bool × Nat=>fan p.1 p.2)
      (encPair (encList encBool) encUnary) encUnary := by
  unfold fan
  fun_prop

@[fun_prop] theorem compile_polytime :
    ComputableInPolyTime compile (encList encBool) (encList encUnary) := by
  unfold compile
  fun_prop

open ClauseRibbon EncodedClauseRibbon Cslib.Logic.PL CNFIndependentFormula

theorem fan_eq (reversed : List Bool) (d : (Fin reversed.length × Fin 3) × Fin 3) :
    fan reversed (rawIndex reversed.length d).val=
      (rawIndex reversed.length (clauseFan (globalClauseOrder (fun c=>reversed.getD c.val false)) d)).val := by
  rcases d with ⟨⟨c,p⟩,j⟩
  have hc : (rawIndex reversed.length ((c,p),j)).val/9=c.val := by rw [rawIndex_val]; dsimp only; omega
  have hp : (rawIndex reversed.length ((c,p),j)).val%9/3=p.val := by rw [rawIndex_val]; dsimp only; omega
  have hj : (rawIndex reversed.length ((c,p),j)).val%3=j.val := by rw [rawIndex_val]; dsimp only; omega
  rw [fan,hc,hp,hj,globalClause_step (fun c=>reversed.getD c.val false) c (p,j)]
  cases hb : reversed.getD c.val false <;> fin_cases p <;> fin_cases j <;>
    simp [step,clauseFan,clauseNext,rawIndex_val,hb]

theorem compile_length (reversed : List Bool) : (compile reversed).length=reversed.length*9 := by
  simp [compile,encoding_length]

theorem compile_lookup (reversed : List Bool) (d : (Fin reversed.length × Fin 3) × Fin 3) :
    (compile reversed).getD (expandedOccurrenceEnumeration (fun c=>reversed.getD c.val false) d).val 0=
      (expandedOccurrenceEnumeration (fun c=>reversed.getD c.val false)
        (clauseFan (globalClauseOrder (fun c=>reversed.getD c.val false)) d)).val := by
  have hi := (expandedOccurrenceEnumeration (fun c=>reversed.getD c.val false) d).isLt
  rw [List.getD_eq_getElem _ _ (by simpa only [compile_length] using hi)]
  simp only [compile,List.getElem_map,List.getElem_range]
  rw [encoding_index,fan_eq,encoding_lookup]

theorem compiledClauseOrder_lookup (reversed : List Bool)
    (l : Fin reversed.length → Fin 3 → Literal Nat)
    (i : Fin (occs (ExactOneToOrdinarySAT.compile (sourceClauses l))).length) :
    (compile reversed).getD i.val 0=(compiledClauseOrder l (fun c=>reversed.getD c.val false) i).val := by
  obtain ⟨d,rfl⟩ := (compiledOccurrenceEquiv l (fun c=>reversed.getD c.val false)).surjective i
  rw [compiledClauseOrder_step]
  exact compile_lookup reversed d

#print axioms compile_polytime
#print axioms compiledClauseOrder_lookup
end SourceCountingReduction.EncodedClauseOrder
