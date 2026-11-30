import Cslib.Foundations.Data.Polynomial.Monotone
import GluonHardness.GraphBatchComposition
import GluonHardness.GraphMedianAccuracy
import GluonHardness.ExactCountingClasses

namespace SourceCountingReduction.GraphRandomRuntime
open Turing.MultiTapeTM EncodedClosedGraphQueries GraphBatchComposition RationalInterpolationRuntime LogarithmicPhysicalMedian
abbrev Seeded := Query×List Bool → Fraction
abbrev seededEnc := encPair queryEnc encBits
abbrev paramEnc := SeededPhysicalMedian.parametersEncoding
abbrev Params := SeededPhysicalMedian.Parameters


variable {X : Type} {encX : X ↪ List Bool} (R : Reduction encX encNat)
def blockSize (p : Polynomial ℕ) (x : X) := p.eval ((encList queryEnc) (R.ask x)).length
def repeats (x : X) := halfRepeats (R.ask x).length
def coins (p : Polynomial ℕ) (x : X) := 2*repeats R x*blockSize R p x
def needed (p : Polynomial ℕ) (q : Query) := p.eval (queryEnc q).length
def clean (F : Query×List Bool → Fraction) (p : Polynomial ℕ) (q : Query) (s : List Bool) :=
  ActualFractionSanitize.sanitize (F (q,s.take (needed p q)))
def median (F : Query×List Bool → Fraction) (p : Polynomial ℕ) (z : Params×Query) :=
  ActualFractionMedian.median ((List.range (2*z.1.1)).map (fun i =>
    clean F p z.2 ((z.1.2.2.drop (i*z.1.2.1)).take z.1.2.1)))

def randomRun (F : Seeded) (p : Polynomial ℕ) (z : X×List Bool) :=
  R.run (fun q => median F p ((repeats R z.1,blockSize R p z.1,z.2),q)) z.1

@[fun_prop] theorem block_time (p : Polynomial ℕ) : ComputableInPolyTime (blockSize R p) encX encUnary :=
  (ComputableInPolyTime.unary_eval p).comp ((ComputableInPolyTime.encoding_length _).comp R.ask_time)
@[fun_prop] theorem needed_time (p : Polynomial ℕ) : ComputableInPolyTime (needed p) queryEnc encUnary :=
  (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length _)

@[fun_prop] theorem repeats_time : ComputableInPolyTime (repeats R) encX encUnary :=
  halfRepeats_polytime.comp (ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list queryEnc).comp R.ask_time))
@[fun_prop] theorem coins_time (p : Polynomial ℕ) : ComputableInPolyTime (coins R p) encX encUnary := by
  unfold coins; fun_prop

theorem sufficient (p : Polynomial ℕ) (x : X) {q : Query} (hq : q∈R.ask x) :
    needed p q≤blockSize R p x := by
  unfold needed blockSize
  apply p.eval_mono
  rw [length_encList]
  have := List.le_sum_of_mem (List.mem_map.mpr ⟨q,hq,rfl⟩ :
    2*(queryEnc q).length+1∈(R.ask x).map (fun q => 2*(queryEnc q).length+1))
  omega

set_option maxHeartbeats 1000000 in
theorem median_time (F : Query×List Bool → Fraction) (p : Polynomial ℕ) (hF : ComputableInPolyTime F seededEnc fractionEncoding) :
    ComputableInPolyTime (median F p) (encPair paramEnc queryEnc) fractionEncoding := by
  unfold median clean
  apply ActualFractionMedian.median_polytime.comp
  apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · apply ActualFractionSanitize.sanitize_polytime.comp
    apply hF.comp
    fun_prop


set_option maxHeartbeats 1500000 in
theorem random_time (F : Seeded) (p : Polynomial ℕ) (hF : ComputableInPolyTime F seededEnc fractionEncoding) :
    ComputableInPolyTime (randomRun R F p) (encPair encX encBits) encNat := by
  have hx := ComputableInPolyTime.fst encX encBits
  have ht := ComputableInPolyTime.snd encX encBits
  have params := ((repeats_time R).comp hx).prod (((block_time R p).comp hx).prod ht)
  have h := (R.run_time paramEnc (median F p) (median_time F p hF)).comp (params.prod hx)
  apply h.of_enc_eq
  intro z; rfl

theorem median_ofFn (F : Query×List Bool → Fraction) (p : Polynomial ℕ) (r B : ℕ) (tape : Fin (2*r*B) → Bool) (q : Query) :
    median F p ((r,B,List.ofFn tape),q)=ActualFractionMedian.median
      (List.ofFn (fun i : Fin (2*r) => clean F p q (List.ofFn (Cslib.BitString.block tape i)))) := by
  unfold median; congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hib : i<2*r := by simpa using hj
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact congrArg (clean F p q) (Cslib.BitString.listBlock_ofFn tape ⟨i,hib⟩)


end SourceCountingReduction.GraphRandomRuntime
