import GluonHardness.SquaredGraphColoringRecovery

namespace SourceCountingReduction.SignedGraphColoringRecovery
set_option maxHeartbeats 1500000
open Color.GadgetPowers
open Turing.MultiTapeTM RationalInterpolationRuntime Color GadgetSelection MedialNetwork MedialChromatic

def sample (m i : ℕ) (y : Fraction) : Fraction := (EncodedColoringRounding.rounded (2*m*(i+1)) y,1)
def samples (m : ℕ) (ys : List Fraction) := ((List.range ys.length).zip ys).map (fun iy => sample m iy.1 iy.2)
def count (m v : ℕ) (ys : List Fraction) :=
  (EncodedColoringRounding.rounded v (ActualHistogramRecovery.recover m (samples m ys))).toNat

@[fun_prop] theorem sample_time : ComputableInPolyTime
    (fun z : (ℕ×ℕ)×Fraction => sample z.1.1 z.1.2 z.2)
    (encPair (encPair encUnary encUnary) fractionEncoding) fractionEncoding := by unfold sample; fun_prop

@[fun_prop] theorem samples_time : ComputableInPolyTime (fun z : ℕ×List Fraction => samples z.1 z.2)
    ActualHistogramRecoveryRuntime.inputEncoding (encList fractionEncoding) := by
  unfold samples; apply ComputableInPolyTime.mapWithInput (encA:=encPair encUnary fractionEncoding)
  · fun_prop
  · apply (sample_time.comp (show ComputableInPolyTime
      (fun z : (ℕ×List Fraction)×(ℕ×Fraction) => ((z.1.1,z.2.1),z.2.2))
      (encPair ActualHistogramRecoveryRuntime.inputEncoding (encPair encUnary fractionEncoding))
      (encPair (encPair encUnary encUnary) fractionEncoding) by fun_prop)).of_enc_eq
    intro z; rfl

theorem count_time : ComputableInPolyTime (fun z : (ℕ×ℕ)×List Fraction => count z.1.1 z.1.2 z.2)
    (encPair (encPair encUnary encUnary) (encList fractionEncoding)) encNat := by
  unfold count
  let enc := encPair (encPair encUnary encUnary) (encList fractionEncoding)
  have hm : ComputableInPolyTime (fun z : (ℕ×ℕ)×List Fraction => z.1.1) enc encUnary := by fun_prop
  have hv : ComputableInPolyTime (fun z : (ℕ×ℕ)×List Fraction => z.1.2) enc encUnary := by fun_prop
  have hys := samples_time.comp (hm.prod (ComputableInPolyTime.snd (encPair encUnary encUnary) (encList fractionEncoding)))
  have ht := ActualHistogramRecoveryRuntime.recover_polytime.comp (hm.prod hys)
  apply (ComputableInPolyTime.intBin_toNat.comp (EncodedColoringRoundingRuntime.rounded_polytime.comp (hv.prod ht))).of_enc_eq
  intro z; rfl

theorem samples_ofFn {n} (m : ℕ) (ys : Fin n → Fraction) :
    samples m (List.ofFn ys)=List.ofFn (fun i => sample m i.val (ys i)) := by
  unfold samples; rw [List.length_ofFn]
  have h : (List.range n).zip (List.ofFn ys)=List.ofFn (fun i : Fin n => (i.val,ys i)) := by
    apply List.ext_getElem <;> simp
  rw [h,List.map_ofFn]; rfl

theorem sample_correct {m e} (W : ClosedFourWiring m e) (i : ℕ) (y : Fraction) (hy : y.2≠0)
    (he : let G := EdgeColoredGadget.colorOrderedQueryGraph W i
          |(value y:ℝ)-ClosedColorGraph.fEvaluation G|≤|ClosedColorGraph.fEvaluation G| /2^(6*(m*(i+1)*6)+2)) :
    (value (sample m i y):ℝ)=
      W.network.evaluate (TensorNetwork.ofCurried (realTensorPower (interpretTensor Y) (i+1))) := by
  let G := EdgeColoredGadget.colorOrderedQueryGraph W i
  have hr := ClosedColorGraph.round_signed_reply G (value y) he
  have hp : (8:ℚ)^(2*m*(i+1))=2^(m*(i+1)*6) := by
    rw [show (8:ℚ)=2^3 by norm_num,←pow_mul]; congr 1; ring
  have hi : EncodedColoringRounding.rounded (2*m*(i+1)) y=ClosedColorGraph.integerEvaluation G := by
    rw [EncodedColoringRounding.rounded_correct _ _ hy,hp]; exact hr
  have hv := EdgeColoredGadget.colorOrdered_realEvaluation (ChainGadget.chainWiring W i)
  change ClosedColorGraph.realEvaluation G=ClosedColorGraph.realEvaluation (ChainGadget.queryGraph W i) at hv
  change (value (_,1):ℝ)=_
  rw [hi]; simp only [value,Int.cast_one,div_one,Rat.cast_intCast]
  rw [←ClosedColorGraph.realEvaluation_eq_integer,hv,ChainGadget.queryGraph_real_evaluation]

theorem count_correct {m} (σ : Equiv.Perm (Dart m))
    (hfull : (RibbonEuler.vertexCycleCount σ:ℤ)-m+boundaryCycleCount σ (RibbonEuler.selected Finset.univ)=
      2*RibbonEuler.componentCount σ Finset.univ)
    (ys : Fin (queryCount m) → Fraction) (hy : ∀ i,(ys i).2≠0)
    (he : ∀ i,let G := EdgeColoredGadget.colorOrderedQueryGraph (medialWiring σ) i.val
      |(value (ys i):ℝ)-ClosedColorGraph.fEvaluation G|≤|ClosedColorGraph.fEvaluation G| /2^(6*(m*(i.val+1)*6)+2)) :
    count m (vertexCount σ) (List.ofFn ys)=SubdivisionInterpolation.properColoringCount (primalGraph σ) := by
  let z := ActualHistogramRecovery.recover m (samples m (List.ofFn ys))
  have hz : z.2≠0 := by
    apply ActualHistogramRecovery.recover_valid
    rw [samples_ofFn]; intro y hy'; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy'; exact one_ne_zero
  have hv : (value z:ℝ)=(SubdivisionInterpolation.properColoringCount (primalGraph σ):ℝ)/8^(vertexCount σ) := by
    unfold z
    rw [samples_ofFn,ActualHistogramRecoverySemantics.recover_hardTensor]
    · have hs := funext (fun i : Fin (queryCount m) => sample_correct (medialWiring σ) i.val (ys i) (hy i) (he i))
      rw [hs]; exact (recoverHardTensor_correct _).trans (medial_chromatic σ hfull)
    · intro i; exact one_ne_zero
  let N := SubdivisionInterpolation.properColoringCount (primalGraph σ)
  have hq : (8:ℚ)^vertexCount σ*value z=(N:ℚ) := by
    have hr : (8:ℝ)^vertexCount σ*(value z:ℝ)=(N:ℝ) := by rw [hv]; dsimp [N]; field_simp
    exact_mod_cast hr
  change (EncodedColoringRounding.rounded _ z).toNat=_
  rw [EncodedColoringRounding.rounded_correct _ _ hz]
  change (⌊(8:ℚ)^vertexCount σ*value z+1/2⌋:ℤ).toNat=N
  rw [hq,show ⌊(N:ℚ)+1/2⌋=(N:ℤ) by apply Int.floor_eq_iff.mpr; push_cast; constructor <;> linarith]
  rfl

end SourceCountingReduction.SignedGraphColoringRecovery
