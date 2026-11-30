import GluonHardness.ClassedWeightEvaluation
import GluonHardness.WeightedScoreCounting

/-! Exact weighted-score counts from the existing seven-class subdivision
counts. This strengthens the semantic recovery from threshold existence to
the complete score histogram; the independent-set count bridge is separate. -/
noncomputable section
namespace ClassedScoreCounting
open SubdivisionInterpolation ClassedWeightEvaluation
open scoped BigOperators

theorem score_bounds {v e : Nat} (g : EdgeList v e) (classes : Fin e → Fin 7)
    (w : Fin 7 → Int) (W : Nat) (hw : ∀ i, -(W : Int) ≤ w i ∧ w i ≤ W)
    (c : VertexColors v) :
    -(e*W : Nat) ≤ weightedScore g classes w c ∧
      weightedScore g classes w c ≤ (e*W : Nat) := by
  have hl : ∑ i : Fin e, -(W : Int) ≤ weightedScore g classes w c := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    · exact (hw _).1
    · omega
  have hh : weightedScore g classes w c ≤ ∑ i : Fin e, (W : Int) := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    · exact (hw _).2
    · omega
  simpa using And.intro hl hh

/-- Reconstruct the shifted score polynomial using positive integer nodes.
Every sample is computed from the same finite collection of subdivision
coloring counts, with the existing exact rational decoder. -/
def recoveredPolynomial {v e : Nat} (g : EdgeList v e) (classes : Fin e → Fin 7)
    (w : Fin 7 → Int) (W : Nat) : Polynomial Rat :=
  Lagrange.interpolate Finset.univ (fun i : Fin (2*(e*W)+1) => (i.val+2 : Rat))
    (fun i => (i.val+2 : Rat)^(e*W) *
      ((∏ j : Fin e, ((i.val+2 : Rat)^w (classes j)-1)/64) *
        decodeCounts e (fun t => transform ((i.val+2 : Rat)^w t))
          (fun j => (ClassedSubdivision.count g classes (e+1) (j.val+1) : Rat))))

theorem recoveredPolynomial_eq {v e : Nat} (g : EdgeList v e)
    (classes : Fin e → Fin 7) (he : 0 < e) (w : Fin 7 → Int) (W : Nat)
    (hw : ∀ i, -(W : Int) ≤ w i ∧ w i ≤ W) (hne : ∀ i, w i ≠ 0) :
    recoveredPolynomial g classes w W =
      WeightedScoreCounting.polynomial (weightedScore g classes w) (e*W) := by
  rw [WeightedScoreCounting.exact_interpolation (weightedScore g classes w)
    (e*W) (2*(e*W)) (fun c => (score_bounds g classes w W hw c).1)
    (fun c => by have := (score_bounds g classes w W hw c).2; push_cast; omega)]
  unfold recoveredPolynomial
  congr 1
  funext i
  congr 1
  apply weighted_score_from_counts g classes he w _ (by positivity)
  intro t ht
  have hp : (0 : Rat) < i.val+2 := by positivity
  have hnot : (i.val+2 : Rat) ≠ 1 := by
    have : (0 : Rat) ≤ i.val := by positivity
    linarith
  exact hne t ((zpow_eq_one_iff_right₀ hp.le hnot).mp ht)

/-- A coefficient is the exact number of colorings with the requested score.
No existence-to-counting inference or counting-hardness hypothesis is used. -/
theorem recovered_coeff_count {v e : Nat} (g : EdgeList v e)
    (classes : Fin e → Fin 7) (he : 0 < e) (w : Fin 7 → Int) (W : Nat)
    (hw : ∀ i, -(W : Int) ≤ w i ∧ w i ≤ W) (hne : ∀ i, w i ≠ 0) (n : Nat) :
    (recoveredPolynomial g classes w W).coeff n =
      (WeightedScoreCounting.count (weightedScore g classes w) ((n : Int)-(e*W)) : Rat) := by
  rw [recoveredPolynomial_eq g classes he w W hw hne]
  exact WeightedScoreCounting.coeff_eq_count _ _
    (fun c => (score_bounds g classes w W hw c).1) n

#print axioms score_bounds
#print axioms recoveredPolynomial_eq
#print axioms recovered_coeff_count
end ClassedScoreCounting
