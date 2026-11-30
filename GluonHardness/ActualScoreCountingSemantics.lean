import GluonHardness.ActualScoreCounting
import GluonHardness.ActualWeightedThresholdSemantics
import GluonHardness.ClassedScoreCounting

namespace SourceCountingReduction.ActualScoreCountingSemantics
open RationalInterpolationRuntime IntegerCoefficientRuntime GaussianRecoveryRuntime
open ActualScoreCounting
open ActualClassedRecovery (Seven sampleCount tupleEquiv powerFraction_valid powerFraction_value)
open scoped BigOperators
set_option maxHeartbeats 2000000

def parameters {e : Nat} (shift bound : Nat) (w : Seven Int) (classes : Fin e → Fin 7) : Parameters :=
  ((shift,bound),(w,List.ofFn (fun i => (classes i).val)))

theorem node_value (i : Nat) : (node i : Rat) = (i+2 : Rat) := by
  simp [node]

theorem sample_valid {e : Nat} (shift bound : Nat) (w : Seven Int) (classes : Fin e → Fin 7)
    (ys : Fin (sampleCount e) → Fraction) (hw : ∀ i, tupleEquiv Int w i ≠ 0)
    (hy : ∀ i, (ys i).2 ≠ 0) (j : Nat) :
    (sample (parameters shift bound w classes) (List.ofFn ys) j).2.2 ≠ 0 := by
  apply mul_ne_zero
  · exact powerFraction_valid _ _ (by norm_num)
  · apply ActualWeightedThresholdSemantics.partition_valid _ w 0 classes ys (by norm_num) _ hw hy
    simp only [value, Int.cast_one, div_one, node_value]
    have : (0 : Rat) ≤ j := by positivity
    linarith

theorem sample_value {e : Nat} (shift bound : Nat) (w : Seven Int) (classes : Fin e → Fin 7)
    (ys : Fin (sampleCount e) → Fraction) (hw : ∀ i, tupleEquiv Int w i ≠ 0)
    (hy : ∀ i, (ys i).2 ≠ 0) (j : Nat) :
    value (sample (parameters shift bound w classes) (List.ofFn ys) j).2 =
      (j+2 : Rat)^shift *
        ((∏ k : Fin e, ((j+2 : Rat)^tupleEquiv Int w (classes k)-1)/64) *
          ClassedWeightEvaluation.decodeCounts e
            (fun t => ClassedWeightEvaluation.transform ((j+2 : Rat)^tupleEquiv Int w t))
            (fun t => value (ys t))) := by
  have hj : 1 < value (node j,1) := by
    simp only [value, Int.cast_one, div_one, node_value]
    have : (0 : Rat) ≤ j := by positivity
    linarith
  unfold sample parameters
  rw [mulFraction_value, powerFraction_value,
    ActualWeightedThresholdSemantics.partition_decodeCounts _ w 0 classes ys (by norm_num) hj hw hy]
  simp only [value, Int.cast_one, div_one, node_value]

theorem samples_ofFn (p : Parameters) (ys : List Fraction) :
    samples p ys = List.ofFn (fun i : Fin (p.1.2+1) => sample p ys i.val) := by
  apply List.ext_getElem
  · simp [samples]
  · intro i hi hj
    simp only [samples, List.getElem_map, List.getElem_range, List.getElem_ofFn]

theorem recover_valid {e : Nat} (shift bound : Nat) (w : Seven Int) (classes : Fin e → Fin 7)
    (ys : Fin (sampleCount e) → Fraction) (hw : ∀ i, tupleEquiv Int w i ≠ 0)
    (hy : ∀ i, (ys i).2 ≠ 0) (n : Nat) :
    (recover ((n,parameters shift bound w classes),List.ofFn ys)).2 ≠ 0 := by
  apply coefficient_den_ne_zero
  intro s hs
  rw [samples_ofFn] at hs
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
  exact sample_valid shift bound w classes ys hw hy i.val

theorem quotient_eq_nat (q : Fraction) (hq : q.2 ≠ 0) (n : Nat)
    (hn : value q = (n : Rat)) : (q.1/q.2).toNat = n := by
  have hq' : (q.2 : Rat) ≠ 0 := by exact_mod_cast hq
  have hnum : q.1 = (n : Int)*q.2 := by
    exact_mod_cast (div_eq_iff hq').mp hn
  rw [hnum, Int.mul_ediv_cancel _ hq]
  simp

/-- The actual binary rational program returns an exact score count when its
input answers are the actual subdivision counts. Polynomial time is proved
separately for this same `recover`, without a specification oracle. -/
theorem recover_count {v e : Nat} (g : SubdivisionInterpolation.EdgeList v e)
    (classes : Fin e → Fin 7) (he : 0 < e) (w : Seven Int) (W : Nat)
    (hw : ∀ i, -(W : Int) ≤ tupleEquiv Int w i ∧ tupleEquiv Int w i ≤ W)
    (hne : ∀ i, tupleEquiv Int w i ≠ 0)
    (ys : Fin (sampleCount e) → Fraction) (hy : ∀ i, (ys i).2 ≠ 0)
    (hc : ∀ i, value (ys i) = (ClassedSubdivision.count g classes (e+1) (i.val+1) : Rat))
    (n : Nat) :
    value (recover ((n,parameters (e*W) (2*(e*W)) w classes),List.ofFn ys)) =
      (WeightedScoreCounting.count (ClassedWeightEvaluation.weightedScore g classes (tupleEquiv Int w))
        ((n : Int)-(e*W)) : Rat) := by
  classical
  let p := parameters (e*W) (2*(e*W)) w classes
  let P := WeightedScoreCounting.polynomial
    (ClassedWeightEvaluation.weightedScore g classes (tupleEquiv Int w)) (e*W)
  have hlo := fun c => (ClassedScoreCounting.score_bounds g classes (tupleEquiv Int w) W hw c).1
  have hhi := fun c => (ClassedScoreCounting.score_bounds g classes (tupleEquiv Int w) W hw c).2
  have hnodes : Function.Injective (fun i : Fin (2*(e*W)+1) => node i.val) := by
    intro i j h
    apply Fin.ext
    change (i.val : Int)+2=(j.val : Int)+2 at h
    exact_mod_cast add_right_cancel h
  have hs := samples_ofFn p (List.ofFn ys)
  have hd : ∀ s ∈ samples p (List.ofFn ys), s.2.2 ≠ 0 := by
    intro s hm
    rw [hs] at hm
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    exact sample_valid _ _ w classes ys hne hy i.val
  have hn : (samples p (List.ofFn ys)).Nodup := by
    rw [hs]
    apply List.nodup_ofFn.mpr
    intro i j hij
    exact hnodes (congrArg Prod.fst hij)
  have hx : ∀ a ∈ samples p (List.ofFn ys), ∀ b ∈ samples p (List.ofFn ys), a.1=b.1 → a=b := by
    intro a ha b hb hab
    rw [hs] at ha hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
    have hij := hnodes hab
    subst j
    rfl
  have hdeg : P.degree < (samples p (List.ofFn ys)).length := by
    rw [hs, List.length_ofFn]
    apply lt_of_le_of_lt Polynomial.degree_le_natDegree
    have hb := WeightedScoreCounting.natDegree_le
      (ClassedWeightEvaluation.weightedScore g classes (tupleEquiv Int w)) (e*W) (2*(e*W))
      (fun c => by have := hhi c; push_cast; omega)
    change P.natDegree ≤ 2*(e*W) at hb
    exact_mod_cast (show P.natDegree < 2*(e*W)+1 by omega)
  have hv : ∀ s ∈ samples p (List.ofFn ys), P.eval (s.1 : Rat) = value s.2 := by
    intro s hm
    rw [hs] at hm
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    rw [sample_value _ _ w classes ys hne hy]
    change P.eval (node i.val : Rat) = _
    rw [node_value, WeightedScoreCounting.eval_eq_partition _ _ hlo _ (by positivity)]
    have hcf : (fun j : Fin (e*(e+1)^6+1) => value (ys j)) =
        (fun j => (ClassedSubdivision.count g classes (e+1) (j.val+1) : Rat)) := funext hc
    rw [hcf]
    apply congrArg (fun z : Rat => (i.val+2 : Rat)^(e*W)*z)
    symm
    apply ClassedWeightEvaluation.weighted_score_from_counts g classes he _ _ (by positivity)
    intro t ht
    have hp : (0 : Rat) < i.val+2 := by positivity
    have hh : (i.val+2 : Rat) ≠ 1 := by
      have : (0 : Rat) ≤ i.val := by positivity
      linarith
    exact hne t ((zpow_eq_one_iff_right₀ hp.le hh).mp ht)
  change value (coefficient n (samples p (List.ofFn ys))) = _
  rw [coefficient_correct n _ hn hx hd P hdeg hv]
  exact WeightedScoreCounting.coeff_eq_count _ _ hlo n

theorem recoverNat_count {v e : Nat} (g : SubdivisionInterpolation.EdgeList v e)
    (classes : Fin e → Fin 7) (he : 0 < e) (w : Seven Int) (W : Nat)
    (hw : ∀ i, -(W : Int) ≤ tupleEquiv Int w i ∧ tupleEquiv Int w i ≤ W)
    (hne : ∀ i, tupleEquiv Int w i ≠ 0)
    (ys : Fin (sampleCount e) → Fraction) (hy : ∀ i, (ys i).2 ≠ 0)
    (hc : ∀ i, value (ys i) = (ClassedSubdivision.count g classes (e+1) (i.val+1) : Rat))
    (n : Nat) :
    recoverNat ((n,parameters (e*W) (2*(e*W)) w classes),List.ofFn ys) =
      WeightedScoreCounting.count (ClassedWeightEvaluation.weightedScore g classes (tupleEquiv Int w))
        ((n : Int)-(e*W)) := by
  apply quotient_eq_nat
  · exact recover_valid _ _ w classes ys hne hy n
  · exact recover_count g classes he w W hw hne ys hy hc n

#print axioms sample_valid
#print axioms sample_value
#print axioms samples_ofFn
#print axioms recover_valid
#print axioms quotient_eq_nat
#print axioms recover_count
#print axioms recoverNat_count

end SourceCountingReduction.ActualScoreCountingSemantics
