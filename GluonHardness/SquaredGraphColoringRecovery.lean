import GluonHardness.SquaredGadgetSelection
import GluonHardness.GraphRelativeRecovery
import GluonHardness.ActualHistogramRecoverySemantics
import GluonHardness.ActualHistogramRecoveryRuntime
import GluonHardness.EncodedColoringRoundingRuntime
import Complexity.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt

/-! Native postprocessing for squared graph queries. The input contains the
primal edge and vertex counts and the list of approximate squared replies. -/
namespace SourceCountingReduction.SquaredGraphColoringRecovery
open RationalInterpolationRuntime Color Color.GadgetSelection Color.SquaredGadgetSelection
open Color.MedialNetwork Color.MedialChromatic Turing.MultiTapeTM

set_option maxHeartbeats 2000000

def sample (m i : Nat) (y : Fraction) : Fraction :=
  (EncodedColoringRounding.rounded (4*m*(i+1)) y, 1)

def roundedSamples (m : Nat) (ys : List Fraction) : List Fraction :=
  ((List.range ys.length).zip ys).map (fun iy => sample m iy.1 iy.2)

def tensor (m : Nat) (ys : List Fraction) : Fraction :=
  ActualHistogramRecovery.recover (2*m) (roundedSamples m ys)

def count (m v : Nat) (ys : List Fraction) : Nat :=
  (EncodedColoringRounding.rounded (2*v) (tensor m ys)).toNat.sqrt

@[fun_prop] theorem sample_polytime : ComputableInPolyTime
    (fun p : (Nat × Nat) × Fraction => sample p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encUnary) fractionEncoding) fractionEncoding := by
  unfold sample
  fun_prop

@[fun_prop] theorem roundedSamples_polytime : ComputableInPolyTime
    (fun p : Nat × List Fraction => roundedSamples p.1 p.2)
    ActualHistogramRecoveryRuntime.inputEncoding (encList fractionEncoding) := by
  unfold roundedSamples
  apply ComputableInPolyTime.mapWithInput (encA := encPair encUnary fractionEncoding)
  · fun_prop
  · apply (sample_polytime.comp (show ComputableInPolyTime
      (fun p : (Nat × List Fraction) × (Nat × Fraction) => ((p.1.1,p.2.1),p.2.2))
      (encPair ActualHistogramRecoveryRuntime.inputEncoding (encPair encUnary fractionEncoding))
      (encPair (encPair encUnary encUnary) fractionEncoding) by fun_prop)).of_enc_eq
    intro p
    rfl

@[fun_prop] theorem tensor_polytime : ComputableInPolyTime
    (fun p : Nat × List Fraction => tensor p.1 p.2)
    ActualHistogramRecoveryRuntime.inputEncoding fractionEncoding := by
  unfold tensor
  apply ActualHistogramRecoveryRuntime.recover_polytime.comp
    (show ComputableInPolyTime (fun p : Nat × List Fraction => (2*p.1, roundedSamples p.1 p.2))
      ActualHistogramRecoveryRuntime.inputEncoding ActualHistogramRecoveryRuntime.inputEncoding by fun_prop)

theorem count_polytime : ComputableInPolyTime
    (fun p : (Nat × Nat) × List Fraction => count p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encUnary) (encList fractionEncoding)) encNat := by
  let enc := encPair (encPair encUnary encUnary) (encList fractionEncoding)
  have ht := tensor_polytime.comp (show ComputableInPolyTime
    (fun p : (Nat × Nat) × List Fraction => (p.1.1,p.2)) enc
    ActualHistogramRecoveryRuntime.inputEncoding by fun_prop)
  have hv : ComputableInPolyTime (fun p : (Nat × Nat) × List Fraction => 2*p.1.2)
      enc encUnary := by fun_prop
  have hround := EncodedColoringRoundingRuntime.rounded_polytime.comp (hv.prod ht)
  have hnat := ComputableInPolyTime.intBin_toNat.comp hround
  apply (ComputableInPolyTime.binary_sqrt.comp hnat).of_enc_eq
  intro p
  rfl

theorem roundedSamples_ofFn {n : Nat} (m : Nat) (ys : Fin n → Fraction) :
    roundedSamples m (List.ofFn ys) = List.ofFn (fun i => sample m i.val (ys i)) := by
  unfold roundedSamples
  rw [List.length_ofFn]
  have hz : (List.range n).zip (List.ofFn ys) =
      List.ofFn (fun i : Fin n => (i.val,ys i)) := by
    apply List.ext_getElem <;> simp
  rw [hz,List.map_ofFn]
  rfl

theorem sample_correct {m e : Nat} (W : ClosedFourWiring m e) (i : Nat) (y : Fraction)
    (hy : y.2 ≠ 0)
    (herr : let g := EdgeColoredGadget.colorOrderedQueryGraph W i
            |(value y : ℝ) - ClosedColorGraph.fEvaluation g ^ 2| ≤
              |ClosedColorGraph.fEvaluation g ^ 2| / 2^(12*(m*(i+1)*6)+2)) :
    (value (sample m i y) : ℝ) =
      ClosedColorGraph.fEvaluation (EdgeColoredGadget.colorOrderedQueryGraph W i)^2 *
        2^(12*m*(i+1)) := by
  let g := EdgeColoredGadget.colorOrderedQueryGraph W i
  have hr := ClosedColorGraph.round_squared_reply g (value y) herr
  have hp : (8 : ℚ)^(4*m*(i+1)) = 2^(2*(m*(i+1)*6)) := by
    rw [show (8 : ℚ) = 2^3 by norm_num, ← pow_mul]
    congr 1; ring
  have hround : EncodedColoringRounding.rounded (4*m*(i+1)) y = ClosedColorGraph.integerEvaluation g ^ 2 := by
    rw [EncodedColoringRounding.rounded_correct _ _ hy, hp]
    exact hr
  change (value (_,1) : ℝ) = ClosedColorGraph.fEvaluation g ^ 2 * _
  rw [hround, ClosedColorGraph.fEvaluation_eq_scaled_integer, div_pow]
  simp only [value, Int.cast_one, div_one, Int.cast_pow]
  rw [← pow_mul, show 12*m*(i+1) = m*(i+1)*6*2 by ring]
  field_simp
  push_cast
  rfl

theorem count_correct {m : Nat} (σ : Equiv.Perm (Dart m))
    (hfull : (RibbonEuler.vertexCycleCount σ : ℤ) - m +
      boundaryCycleCount σ (RibbonEuler.selected Finset.univ) =
        2 * RibbonEuler.componentCount σ Finset.univ)
    (ys : Fin (queryCount (2*m)) → Fraction) (hy : ∀ i, (ys i).2 ≠ 0)
    (herr : ∀ i, let g := EdgeColoredGadget.colorOrderedQueryGraph (medialWiring σ) i.val
            |(value (ys i) : ℝ) - ClosedColorGraph.fEvaluation g ^ 2| ≤
              |ClosedColorGraph.fEvaluation g ^ 2| / 2^(12*(m*(i.val+1)*6)+2)) :
    count m (vertexCount σ) (List.ofFn ys) =
      SubdivisionInterpolation.properColoringCount (primalGraph σ) := by
  let v := vertexCount σ
  let n := SubdivisionInterpolation.properColoringCount (primalGraph σ)
  let t := tensor m (List.ofFn ys)
  have ht : t.2 ≠ 0 := by
    apply ActualHistogramRecovery.recover_valid
    rw [roundedSamples_ofFn]
    intro y hy'
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy'
    exact one_ne_zero
  have h : (value t : ℝ) = ((n : ℝ) / 8^v)^2 := by
    change (value (ActualHistogramRecovery.recover _ _) : ℝ) = _
    rw [roundedSamples_ofFn, ActualHistogramRecoverySemantics.recover_hardTensor]
    · have hs := funext (fun i : Fin (queryCount (2*m)) => sample_correct (medialWiring σ) i.val (ys i) (hy i) (herr i))
      rw [hs]
      exact (recoverSquare_correct (medialWiring σ)).trans (congrArg (fun x : ℝ => x^2) (medial_chromatic σ hfull))
    · intro i
      exact one_ne_zero
  have hscale : (8 : ℝ)^(2*v) * (value t : ℝ) = (n : ℝ)^2 := by
    rw [h, div_pow, show 2*v = v*2 by omega, pow_mul]
    field_simp
  have hq : (8 : ℚ)^(2*v) * value t = (n : ℚ)^2 := by exact_mod_cast hscale
  have hr : EncodedColoringRounding.rounded (2*v) t = ((n^2 : ℕ) : ℤ) := by
    rw [EncodedColoringRounding.rounded_correct _ _ ht]
    change ⌊(8 : ℚ)^(2*v)*value t+1/2⌋ = _
    rw [hq]
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  change (EncodedColoringRounding.rounded (2*v) t).toNat.sqrt = n
  rw [hr, Int.toNat_natCast, sq, Nat.sqrt_eq]

#print axioms count_polytime
#print axioms count_correct
end SourceCountingReduction.SquaredGraphColoringRecovery
