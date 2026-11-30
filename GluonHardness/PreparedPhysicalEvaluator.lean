import GluonHardness.BinarySupportCache
import GluonHardness.BinaryVertexWeights
import GluonHardness.RoundedPhysicalEvaluator

namespace Color.PreparedPhysicalEvaluator
open BinaryScatteringPreparation BinaryVertexWeights
open SourceCountingReduction RationalInterpolationRuntime
open ColoredRankedConvolution ColoredTransformTable ColoredArrayConvolution RankArrayProgram
open FourGluonSeed SeparableTreeVertices PhysicalRankArray InclusiveArrayAmplitude
open PhysicalRankStageCertificate RankFixedPointError RankGateRelations
open TransformGateBounds TransformGateValues PhysicalCircuitHistory
open RationalPolarizationFrame TreePartitions
set_option maxHeartbeats 1600000
variable {n : ℕ}

def rounded (b : ℕ) (r : Fraction) : Fixed b := ⟨BinaryQuadraticRounding.nearest b r⟩
def roundedPair (b : ℕ) (z : BinaryQuadraticRounding.Pair) : Fixed b :=
  ⟨BinaryQuadraticRounding.approximate b z⟩

theorem rounded_error {r x} (b : ℕ) (h : Rep r x) :
    |DyadicCircuitEvaluation.decode b (rounded b r).raw-(x:ℝ)|≤1/(2:ℝ)^b := by
  rw [←h.2]; exact (BinaryQuadraticRounding.nearest_error b h.1).trans
    (div_le_div_of_nonneg_right (by norm_num) (by positivity))

theorem pair_error {r x} (b : ℕ) (h : Represents r x) :
    |DyadicCircuitEvaluation.decode b (roundedPair b r).raw-x|≤1/(2:ℝ)^b := by
  rw [←h.2.2]; exact BinaryQuadraticRounding.approximate_error _ _ h.1 h.2.1

def cached {A : Type} (n q : ℕ) (f : Mask → A) : Table A q n :=
  BinarySupportCache.fromCache (BinarySupportCache.build n f).1

@[simp] theorem read_cached {A : Type} (f : Mask → A) {q : ℕ} (w : Word q n) :
    read n (cached n q f) w = f (mask (support w)) := by
  unfold cached; rw [BinarySupportCache.build_spec]; exact BinarySupportCache.lookup _ _

def leaf (p : Momenta) (x : Word 16 n) (o : Component) : Fraction :=
  if h : (support x).card=1 then
    let i := (support x).min' (Finset.card_pos.mp (by omega))
    let c := state ((x i).getD 0)
    if o.1=c.2 then frameEntry p i c.1 o.2 else (0,1)
  else (0,1)

def prepared (b n : ℕ) (p : Momenta) : Data (Fixed b) 16 n where
  weights :=
    { left o i j := cached n 16 fun s => roundedPair b (cubic p s o i j)
      right o i j := cached n 16 fun s => roundedPair b (cubic p s o j i)
      four o i j k := let v := roundedPair b (quarticPair o i j k); tabulate 16 n (fun _ => v) }
  half := rounded b (1,2)
  sixth := rounded b (1,6)
  propagator := cached n 16 fun s => rounded b (reciprocal p s)
  singleton := make fun o => tabulate 16 n fun x => rounded b (leaf p x o)

def external (b : ℕ) (p : Momenta) (r : Fin n) (c : Fin n → Fin 16) (i : Fin 4) :=
  rounded b (frameEntry p r (state (c r)).1 i)

abbrev pols (p : Fin n → RationalMomentumHeight.Q4) :=
  fun i (j : Fin 2) => liftQ (frame (p i) j)
abbrev actualLegs (p : Fin n → RationalMomentumHeight.Q4) :=
  legs (fun i => liftQ (p i)) (pols p)

theorem leaf_error (b : ℕ) (p : Fin n → RationalMomentumHeight.Q4) (x : Word 16 n) (o : Component) :
    |DyadicCircuitEvaluation.decode b (rounded b (leaf (encoded p) x o)).raw -
      singletonValue (actualLegs p) x o|≤1/2^b := by
  have zeroErr := rounded_error b rep_zero
  simp only [Rat.cast_zero] at zeroErr
  by_cases h : (support x).card=1
  · let i := (support x).min' (Finset.card_pos.mp (by omega : 0<(support x).card))
    let c := state ((x i).getD 0)
    by_cases he : o.1=c.2
    · simpa only [leaf,singletonValue,dif_pos h,i,c,actualLegs,col,pol,legs,he,if_true,pols,liftQ] using
        rounded_error b (frameEntry_correct p i c.1 o.2)
    · simpa only [leaf,singletonValue,dif_pos h,actualLegs,col,pol,legs,show o.1≠(state ((x i).getD 0)).2 from he,if_false,i] using zeroErr
  · simpa only [leaf,singletonValue,dif_neg h] using zeroErr

theorem prepared_rel (b D : ℕ) {M : ℝ} (hM : 2≤M) (p : Fin n → RationalMomentumHeight.Q4) :
    let a := prepared b n (encoded p)
    let d := annotateData (data (actualLegs p))
    Environment (Accurate b D M) a d a.singleton d.singleton := by
  dsimp only
  constructor
  · intro o x
    simp only [prepared,annotateData,annotateBank,get_make,data,annotate,read_tabulate]
    exact literal_accurate hM (leaf_error b p x o)
  · intro o i j x
    simp only [prepared,annotateData,annotateCoeffs,data,VertexArraySemantics.weights,annotate,read_tabulate,read_cached]
    exact literal_accurate hM (pair_error b (cubic_rep p _ o i j))
  · intro o i j x
    simp only [prepared,annotateData,annotateCoeffs,data,VertexArraySemantics.weights,annotate,read_tabulate,read_cached]
    rw [←PreparedRankCoefficients.right_form,PreparedRankCoefficients.left_form]
    exact literal_accurate hM (pair_error b (cubic_rep p _ o j i))
  · intro o i j k x
    simp only [prepared,annotateData,annotateCoeffs,data,VertexArraySemantics.weights,annotate,read_tabulate]
    exact literal_accurate hM (pair_error b (quartic_rep o i j k))
  · exact literal_accurate hM (by simpa [prepared,data] using rounded_error b (show Rep (1,2) (1/2) by norm_num [Rep,value]))
  · exact literal_accurate hM (by simpa [prepared,data] using rounded_error b (show Rep (1,6) (1/6) by norm_num [Rep,value]))
  · intro x
    simp only [prepared,annotateData,data,annotate,read_tabulate,read_cached]
    have hs : subsetMomentum (actualLegs p).p (support x)=liftQ (∑ i∈support x,p i) := by
      funext μ; simp [actualLegs,legs,subsetMomentum,liftQ,Finset.sum_apply]
    rw [hs,dot_cast,←Rat.cast_inv]
    exact literal_accurate hM (rounded_error b (reciprocal_correct p _))

def evaluate (n L k : ℕ) (p : Momenta) (r : Fin n) : ℤ :=
  let b := RoundedPhysicalEvaluator.precision n L k
  (RoundedPhysicalEvaluator.run (prepared b n p) (external b p r) r (fun c => (state c).2)).raw

theorem absolute_error {n L k : ℕ} (p : Fin n → RationalMomentumHeight.Q4)
    (hp : ∀ i,RationalMomentumHeight.Height L (p i))
    (hnul : ∀ i,RationalMomentumHeight.dot (p i) (p i)=0) (hnz : ∀ i,p i≠0) (root : Fin n) (hn : 3≤n) :
    |DyadicCircuitEvaluation.decode (RoundedPhysicalEvaluator.precision n L k) (evaluate n L k (encoded p) root) -
      TreeInclusiveObservable.squaredNorm (fun i => liftQ (p i)) (pols p) root|≤1/(2:ℝ)^k := by
  apply RoundedPhysicalEvaluator.accuracy p hp _ (fun i j μ => by change |((frame (p i) j μ : ℚ):ℝ)| ≤ 1; exact_mod_cast frame_bounded (hnul i) (hnz i) j μ) root hn
  · apply prepared_rel
    have h : 1≤outputBits n L := by unfold outputBits; omega
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h
  · intro c i; exact rounded_error _ (frameEntry_correct p root (state (c root)).1 i)

end Color.PreparedPhysicalEvaluator
