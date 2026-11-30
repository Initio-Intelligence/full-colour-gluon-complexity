import GluonHardness.GeometricBinaryDecision
import Cslib.Foundations.Data.Polynomial.Monotone
import Complexity.Computability.Complexity.Classes.BPP.Reduction

namespace GeometricHamiltonian.BinaryReduction
open Turing.MultiTapeTM Labels SourceCountingReduction RationalInterpolationRuntime LogarithmicPhysicalMedian
abbrev Seeded := Query×List Bool → Fraction
abbrev seededEnc := encPair queryEnc encBits
abbrev paramEnc := SeededPhysicalMedian.parametersEncoding
abbrev Params := SeededPhysicalMedian.Parameters

def queries (g : Graph) := (List.range (g.length.choose 2+1)).map (query g)
def blockSize (p : Polynomial ℕ) (g : Graph) := p.eval ((encList queryEnc) (queries g)).length
def repeats (g : Graph) := halfRepeats (g.length.choose 2+1)
def coins (p : Polynomial ℕ) (g : Graph) := 2*repeats g*blockSize p g
def needed (p : Polynomial ℕ) (q : Query) := p.eval (queryEnc q).length
def clean (F : Query×List Bool → Fraction) (p : Polynomial ℕ) (q : Query) (s : List Bool) :=
  ActualFractionSanitize.sanitize (F (q,s.take (needed p q)))
def median (F : Query×List Bool → Fraction) (p : Polynomial ℕ) (z : Params×Query) :=
  ActualFractionMedian.median ((List.range (2*z.1.1)).map (fun i =>
    clean F p z.2 ((z.1.2.2.drop (i*z.1.2.1)).take z.1.2.1)))
def randomRun (F : Query×List Bool → Fraction) (p : Polynomial ℕ) (z : Graph×List Bool) :=
  verdict z.1 ((queries z.1).map (fun q => median F p ((repeats z.1,blockSize p z.1,z.2),q)))

@[fun_prop] theorem queries_time : ComputableInPolyTime queries graphEnc (encList queryEnc) := by
  unfold queries; apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · exact query_time
@[fun_prop] theorem block_time (p : Polynomial ℕ) : ComputableInPolyTime (blockSize p) graphEnc encUnary :=
  (ComputableInPolyTime.unary_eval p).comp ((ComputableInPolyTime.encoding_length _).comp queries_time)
@[fun_prop] theorem needed_time (p : Polynomial ℕ) : ComputableInPolyTime (needed p) queryEnc encUnary :=
  (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length _)
@[fun_prop] theorem repeats_time : ComputableInPolyTime repeats graphEnc encUnary := by
  unfold repeats; apply halfRepeats_polytime.comp
  exact ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
@[fun_prop] theorem coins_time (p : Polynomial ℕ) : ComputableInPolyTime (coins p) graphEnc encUnary := by
  unfold coins; fun_prop

theorem sufficient (p : Polynomial ℕ) (g : Graph) {q : Query} (hq : q∈queries g) :
    needed p q≤blockSize p g := by
  unfold needed blockSize
  apply p.eval_mono
  rw [length_encList]
  have := List.le_sum_of_mem (List.mem_map.mpr ⟨q,hq,rfl⟩ :
    2*(queryEnc q).length+1∈(queries g).map (fun q => 2*(queryEnc q).length+1))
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
theorem random_time (F : Query×List Bool → Fraction) (p : Polynomial ℕ) (hF : ComputableInPolyTime F seededEnc fractionEncoding) :
    ComputableInPolyTime (randomRun F p) (encPair graphEnc encBits) encBool := by
  have ht := median_time F p hF
  have ans : ComputableInPolyTime (fun z : Graph×List Bool =>
      (queries z.1).map (fun q => median F p ((repeats z.1,blockSize p z.1,z.2),q)))
      (encPair graphEnc encBits) (encList fractionEncoding) := by
    apply ComputableInPolyTime.mapWithInput (encA:=queryEnc)
    · exact queries_time.comp (ComputableInPolyTime.fst _ _)
    · have arg : ComputableInPolyTime (fun x : (Graph×List Bool)×Query =>
          ((repeats x.1.1,blockSize p x.1.1,x.1.2),x.2))
          (encPair (encPair graphEnc encBits) queryEnc) (encPair paramEnc queryEnc) := by fun_prop
      exact ht.comp arg
  have h := verdict_time.comp ((ComputableInPolyTime.fst graphEnc encBits).prod ans)
  exact h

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

end GeometricHamiltonian.BinaryReduction
