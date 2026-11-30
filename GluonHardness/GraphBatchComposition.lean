import GluonHardness.EncodedClosedGraphQueries
import GluonHardness.ActualPrimalEvaluatorRuntime

namespace SourceCountingReduction.GraphBatchComposition
open Turing.MultiTapeTM EncodedClosedGraphQueries RationalInterpolationRuntime
set_option maxHeartbeats 1000000

structure Reduction {X Y : Type} (encX : X ↪ List Bool) (encY : Y ↪ List Bool) where
  ask : X → List Query
  run : (Query → Fraction) → X → Y
  ask_time : ComputableInPolyTime ask encX (encList queryEnc)
  run_time : ∀ {P : Type} (encP : P ↪ List Bool) (f : P×Query → Fraction),
    ComputableInPolyTime f (encPair encP queryEnc) fractionEncoding →
    ComputableInPolyTime (fun z : P×X => run (fun q => f (z.1,q)) z.2) (encPair encP encX) encY

def leaf : Reduction queryEnc fractionEncoding where
  ask q := [q]
  run f q := f q
  ask_time := by fun_prop
  run_time _ _ hf := hf

variable {A B C D : Type} {eA : A ↪ List Bool} {eB : B ↪ List Bool} {eC : C ↪ List Bool} {eD : D ↪ List Bool}

def many (r : Reduction eB eC) (requests : A → List B) (decode : A×List C → D)
    (hr : ComputableInPolyTime requests eA (encList eB))
    (hd : ComputableInPolyTime decode (encPair eA (encList eC)) eD) : Reduction eA eD where
  ask x := (requests x).flatMap r.ask
  run f x := decode (x,(requests x).map (r.run f))
  ask_time := by
    apply ComputableInPolyTime.of_tidy
    exact ComputableTidilyInPolyTime.flatMapWithInput hr.tidy (r.ask_time.comp (ComputableInPolyTime.snd eA eB)).tidy
  run_time := by
    intro P encP f hf
    let enc := encPair encP eA
    have hx := ComputableInPolyTime.snd encP eA
    have hr' := hr.comp hx
    have harg : ComputableInPolyTime (fun z : (P×A)×B => (z.1.1,z.2)) (encPair enc eB) (encPair encP eB) := by fun_prop
    have hw := (r.run_time encP f hf).comp harg
    have hlist : ComputableInPolyTime (fun z : P×A => (requests z.2).map (r.run (fun q => f (z.1,q))))
        enc (encList eC) := by
      apply ComputableInPolyTime.mapWithInput (encA:=eB)
      · exact hr'
      · exact hw
    exact hd.comp (hx.prod hlist)

def pre (r : Reduction eB eC) (p : A → B) (hp : ComputableInPolyTime p eA eB) : Reduction eA eC where
  ask x := r.ask (p x)
  run f x := r.run f (p x)
  ask_time := r.ask_time.comp hp
  run_time := by
    intro P encP f hf
    exact (r.run_time encP f hf).comp ((ComputableInPolyTime.fst encP eA).prod
      (hp.comp (ComputableInPolyTime.snd encP eA)))

theorem child_good (r : Reduction eB eC) (requests : A → List B) (decode : A×List C → D)
    (hr : ComputableInPolyTime requests eA (encList eB)) (hd : ComputableInPolyTime decode (encPair eA (encList eC)) eD) (x : A) (P : Query → Prop) (h : ∀ q∈(many r requests decode hr hd).ask x,P q)
    (b : B) (hb : b∈requests x) : ∀ q∈r.ask b,P q :=
  fun q hq => h q (List.mem_flatMap.mpr ⟨b,hb,hq⟩)

theorem uniform (r : Reduction eA eB) (f : Query → Fraction) (hf : ComputableInPolyTime f queryEnc fractionEncoding) :
    ComputableInPolyTime (r.run f) eA eB := by
  have h := r.run_time encUnit (fun z : Unit×Query => f z.2) (hf.comp (.snd _ _))
  exact h.comp ((ComputableInPolyTime.const ()).prod (ComputableInPolyTime.id' (encIn:=eA)))

end SourceCountingReduction.GraphBatchComposition
