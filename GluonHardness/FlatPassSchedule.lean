import GluonHardness.PhysicalProgramPasses
import Complexity.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

namespace Color.FlatPassSchedule
open Turing.MultiTapeTM FlatPhysicalConvolution PhysicalCellRuntime
open ColoredRegisterSchedule ColoredRegisterConvolution ColoredCoordinatePasses ColoredTableMachine
set_option maxHeartbeats 1400000
abbrev Cmd := ℕ×Op
abbrev cmdEnc := encPair encUnary opEnc
abbrev listEnc := encList cmdEnc

def record {n : ℕ} (c : Slot n × Instruction n) : Cmd := ((slotId c.1).val,desc c.2)

def prep (n : ℕ) (side : Bool) (k : ℕ) : List Cmd :=
  let s := if side then 5+n+k else 4+k
  (s,((1,if side then 1 else 0),(k,0)))::
    (List.range n).reverse.map (fun i => (s,((2,s),(i,0))))

def finish (n k : ℕ) : List Cmd :=
  (2,((0,0),(0,0)))::((List.range (k+1)).map (fun i =>
    (2,((4,2),(4+i%(n+1),5+n+(k-i)%(n+1)))))) ++
  (List.range n).map (fun i => (2,((3,2),(i,0)))) ++
  [(3,((5,0),(k,0)))]

def code (n : ℕ) : List Cmd :=
  let ks := (List.range (n+1)).reverse
  ks.flatMap (prep n true) ++ ks.flatMap (prep n false) ++ ks.flatMap (finish n)

private theorem order_vals (n : ℕ) : (order n).map Fin.val=(List.range n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh := congrArg (List.map Nat.succ) ih
    simp only [List.map_map,Function.comp_def,←List.map_reverse] at hh
    rw [order,List.map_append,List.map_map]
    rw [List.range_succ_eq_map,List.reverse_cons]
    simpa [Function.comp_def] using congrArg (fun l => l++[0]) hh

private theorem stage_eq {n : ℕ} (side : Bool) (k : Fin (n+1)) :
    (ColoredRegisterSchedule.stage (side,k)).map record=prep n side k := by
  simp only [prep,ColoredRegisterSchedule.stage,coords,List.map_cons,List.map_map,←order_vals,List.map_map]
  cases side <;> rfl

private theorem result_eq {n : ℕ} (k : Fin (n+1)) :
    (resultStage k).map record=finish n k := by
  have h := congrArg List.reverse (order_vals n)
  simp only [List.reverse_reverse,←List.map_reverse] at h
  simp only [finish,resultStage,multiply,coords,List.map_append,List.map_cons,List.map_map,←h]
  rfl

private theorem fin_vals (n : ℕ) : (List.finRange n).map Fin.val=List.range n := by
  apply List.ext_getElem <;> simp

theorem code_exact (n : ℕ) : (program n).map record=code n := by
  simp only [program,keys,List.reverse_append,List.map_append,List.flatMap_append,List.map_flatMap,
    Function.comp_def]
  have h (side : Bool) : (List.ofFn (fun i : Fin (n+1) => (side,i))).reverse.flatMap
      (fun k => (ColoredRegisterSchedule.stage k).map record)=
      (List.range (n+1)).reverse.flatMap (prep n side) := by
    rw [List.ofFn_eq_map, ←List.map_reverse, List.flatMap_map,←fin_vals,←List.map_reverse,List.flatMap_map]
    simp only [Function.comp_def,stage_eq]
  rw [h,h]; simp only [code,←fin_vals,←List.map_reverse,List.flatMap_map,Function.comp_def,result_eq,List.append_assoc]

theorem code_time : ComputableInPolyTime code encUnary listEnc := by
  have hp (side : Bool) : ComputableInPolyTime (fun x : ℕ×ℕ => prep x.1 side x.2)
      (encPair encUnary encUnary) listEnc := by
    cases side <;> unfold prep <;> dsimp only <;> fun_prop
  have hf : ComputableInPolyTime (fun x : ℕ×ℕ => finish x.1 x.2) (encPair encUnary encUnary) listEnc := by
    have hm (f : (ℕ×ℕ)×ℕ → ℕ) (hf : ComputableInPolyTime f (encPair (encPair encUnary encUnary) encUnary) encUnary) :
        ComputableInPolyTime (fun x => f x%(x.1.1+1)) (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      ComputableInPolyTime.unary_mod.comp (hf.prod (by fun_prop))
    have hm₁ := hm (fun x => x.2) (by fun_prop)
    have hm₂ := hm (fun x => x.1.2-x.2) (by fun_prop)
    have hmul : ComputableInPolyTime (fun x : ℕ×ℕ => (List.range (x.2+1)).map (fun i =>
        ((2,((4,2),(4+i%(x.1+1),5+x.1+(x.2-i)%(x.1+1)))) : Cmd))) (encPair encUnary encUnary) listEnc := by
      apply ComputableInPolyTime.mapWithInput (encA:=encUnary) <;> fun_prop
    unfold finish; fun_prop
  have hk : ComputableTidilyInPolyTime (fun n : ℕ => (List.range (n+1)).reverse) encUnary (encList encUnary) := by fun_prop
  have h₁ := ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.flatMapWithInput (f:=fun n k => prep n true k) (encB:=cmdEnc) hk (hp true).tidy)
  have h₂ := ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.flatMapWithInput (f:=fun n k => prep n false k) (encB:=cmdEnc) hk (hp false).tidy)
  have h₃ := ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.flatMapWithInput (f:=finish) (encB:=cmdEnc) hk hf.tidy)
  unfold code; dsimp only; fun_prop

end Color.FlatPassSchedule
