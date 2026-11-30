import GluonHardness.ActualWeightedThreshold
import GluonHardness.ActualClassedRecoverySemantics

namespace SourceCountingReduction.ActualWeightedThresholdSemantics
open ActualWeightedThreshold ActualClassedRecovery RationalInterpolationRuntime GaussianRecoveryRuntime
open scoped BigOperators
set_option maxHeartbeats 2000000

theorem weights_coord (x : Fraction) (w : Seven Int) (i : Fin 7) :
    coords (weights x w) i=signedPower x (tupleEquiv Int w i) := by fin_cases i <;> rfl

theorem transformed_coord (z : Seven Fraction) (i : Fin 7) :
    coords (transformed z) i=transform (coords z i) := by fin_cases i <;> rfl

theorem weightList_get (z : Seven Fraction) (i : Fin 7) :
    (weightList z).getD i.val (1,1)=coords z i := by fin_cases i <;> rfl

theorem prefactor_ofFn {e : Nat} (z : Seven Fraction) (classes : Fin e → Fin 7) :
    prefactor z (List.ofFn (fun i => (classes i).val))=
      productFractions (List.ofFn (fun i => edgeFactor (coords z (classes i)))) := by
  simp only [prefactor,List.map_ofFn,Function.comp_def,weightList_get]

theorem prefactor_valid {e : Nat} (z : Seven Fraction) (classes : Fin e → Fin 7)
    (hz : ∀ i,(coords z i).2≠0) : (prefactor z (List.ofFn (fun i => (classes i).val))).2≠0 := by
  rw [prefactor_ofFn]
  apply productFractions_valid
  intro y hy
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
  exact edgeFactor_valid _ (hz _)

theorem prefactor_value {e : Nat} (z : Seven Fraction) (classes : Fin e → Fin 7)
    (hz : ∀ i,(coords z i).2≠0) :
    value (prefactor z (List.ofFn (fun i => (classes i).val)))=
      ∏ i : Fin e,(value (coords z (classes i))-1)/64 := by
  rw [prefactor_ofFn,productFractions_value,List.map_ofFn,List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro i _
  exact edgeFactor_value _ (hz _)

theorem base_numerator_nonzero (x : Fraction) (hx : 1<value x) : x.1≠0 := by
  intro h
  norm_num [value,h] at hx

theorem weights_valid (x : Fraction) (w : Seven Int) (hx : x.2≠0) (hlarge : 1<value x) :
    ∀ i,(coords (weights x w) i).2≠0 := by
  intro i
  rw [weights_coord]
  exact signedPower_valid x _ hx (base_numerator_nonzero x hlarge)

theorem weights_value (x : Fraction) (w : Seven Int) (i : Fin 7) :
    value (coords (weights x w) i)=value x^(tupleEquiv Int w i) := by
  rw [weights_coord,signedPower_value]

theorem weights_ne_one (x : Fraction) (w : Seven Int) (hx : 1<value x)
    (hw : ∀ i,tupleEquiv Int w i≠0) : ∀ i,value (coords (weights x w) i)≠1 := by
  intro i he
  rw [weights_value] at he
  exact hw i ((zpow_eq_one_iff_right₀ (by linarith : 0≤value x) (ne_of_gt hx)).mp he)

theorem transformed_valid (z : Seven Fraction) (hz : ∀ i,(coords z i).2≠0)
    (hne : ∀ i,value (coords z i)≠1) : ∀ i,(coords (transformed z) i).2≠0 := by
  intro i
  rw [transformed_coord]
  exact transform_valid _ (hz i) (hne i)

theorem partition_valid {e : Nat} (x : Fraction) (w : Seven Int) (K : Int)
    (classes : Fin e → Fin 7) (ys : Fin (sampleCount e) → Fraction)
    (hx : x.2≠0) (hlarge : 1<value x) (hw : ∀ i,tupleEquiv Int w i≠0) (hy : ∀ i,(ys i).2≠0) :
    (partition ((x,w),(K,List.ofFn (fun i => (classes i).val))) (List.ofFn ys)).2≠0 := by
  have hz := weights_valid x w hx hlarge
  have ht := transformed_valid _ hz (weights_ne_one x w hlarge hw)
  unfold partition
  apply mul_ne_zero
  · exact prefactor_valid _ classes hz
  · exact ActualClassedRecovery.recover_valid _ ht
      (by intro y h; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h; exact hy i)

theorem partition_decodeCounts {e : Nat} (x : Fraction) (w : Seven Int) (K : Int)
    (classes : Fin e → Fin 7) (ys : Fin (sampleCount e) → Fraction)
    (hx : x.2≠0) (hlarge : 1<value x) (hw : ∀ i,tupleEquiv Int w i≠0) (hy : ∀ i,(ys i).2≠0) :
    value (partition ((x,w),(K,List.ofFn (fun i => (classes i).val))) (List.ofFn ys))=
      (∏ i : Fin e,(value x^(tupleEquiv Int w (classes i))-1)/64)*
        ClassedWeightEvaluation.decodeCounts e
          (fun i => ClassedWeightEvaluation.transform (value x^(tupleEquiv Int w i)))
          (fun i => value (ys i)) := by
  have hz := weights_valid x w hx hlarge
  have ht := transformed_valid _ hz (weights_ne_one x w hlarge hw)
  unfold partition
  rw [mulFraction_value,prefactor_value _ classes hz]
  simp only [List.length_ofFn]
  rw [ActualClassedRecoverySemantics.recover_decodeCounts e _ ys ht hy]
  simp only [transformed_coord,transform_value _ (hz _),weights_value,ClassedWeightEvaluation.transform]

/-- Exact finite weighted-score decision from actual classed subdivision counts. -/
theorem decision_correct {v e : Nat} (g : SubdivisionInterpolation.EdgeList v e)
    (classes : Fin e → Fin 7) (he : 0<e) (x : Fraction) (w : Seven Int) (K : Int)
    (ys : Fin (sampleCount e) → Fraction) (hx : x.2≠0) (hlarge : 1<value x)
    (hcard : (64 : Rat)^v<value x) (hw : ∀ i,tupleEquiv Int w i≠0)
    (hy : ∀ i,(ys i).2≠0)
    (hcounts : ∀ i,value (ys i)=(ClassedSubdivision.count g classes (e+1) (i.val+1) : Rat)) :
    decideThreshold (((x,w),(K,List.ofFn (fun i => (classes i).val))),List.ofFn ys)=true ↔
      ∃ c : SubdivisionInterpolation.VertexColors v,K≤ClassedWeightEvaluation.weightedScore g classes (tupleEquiv Int w) c := by
  unfold decideThreshold
  rw [lessEqual_correct _ _ (signedPower_valid x K hx (base_numerator_nonzero x hlarge))
    (partition_valid x w K classes ys hx hlarge hw hy),signedPower_value,
    partition_decodeCounts x w K classes ys hx hlarge hw hy]
  have hc : (fun i : Fin (e*(e+1)^6+1) => value (ys i))=
      (fun i => (ClassedSubdivision.count g classes (e+1) (i.val+1) : Rat)) := funext hcounts
  rw [hc]
  exact ClassedWeightEvaluation.decide_score_from_counts g classes he (tupleEquiv Int w) K
    (value x) hlarge hcard hw

#print axioms weights_coord
#print axioms prefactor_value
#print axioms partition_valid
#print axioms partition_decodeCounts
#print axioms decision_correct
end SourceCountingReduction.ActualWeightedThresholdSemantics
