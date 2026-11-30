import GluonHardness.ClassedSubdivision
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import GluonHardness.KroneckerCoefficient
import GluonHardness.WeightedScoreThreshold

/-! Algebraic conversion of the seven-class subdivision polynomial to a
weighted equality partition function. Coefficient decoding/runtime are separate. -/
noncomputable section
namespace ClassedWeightEvaluation
open SubdivisionInterpolation
open scoped BigOperators

def classPolynomial {v e : Nat} (g : EdgeList v e) (classes : Fin e → Fin 7) :
    MvPolynomial (Fin 7) Rat :=
  ∑ c : VertexColors v,∏ i : Fin e,
    (MvPolynomial.X (classes i)-1+MvPolynomial.C (64*delta g c i))

theorem kronecker_identity {v e : Nat} (g : EdgeList v e)
    (classes : Fin e → Fin 7) (B : Nat) :
    MvPolynomial.eval₂ Polynomial.C (fun t : Fin 7 => Polynomial.X^(B^t.val))
      (classPolynomial g classes)=ClassedSubdivision.encodedPolynomial g classes B := by
  simp [classPolynomial,ClassedSubdivision.encodedPolynomial,ClassedSubdivision.factor]

def transform (z : Rat) : Rat := (z+63)/(z-1)

theorem transformed_factor {v e : Nat} (g : EdgeList v e) (c : VertexColors v)
    (i : Fin e) (z : Rat) (hz : z≠1) :
    ((z-1)/64)*(transform z-1+64*delta g c i)=
      if c (g.left i)=c (g.right i) then z else 1 := by
  have hd : z-1≠0 := sub_ne_zero.mpr hz
  unfold transform delta
  split_ifs <;> field_simp <;> ring

/-- Evaluating the decoded class polynomial at seven rational substitutions
gives the literal sum over colorings with one weight for each monochromatic edge. -/
theorem weighted_partition {v e : Nat} (g : EdgeList v e)
    (classes : Fin e → Fin 7) (z : Fin 7 → Rat) (hz : ∀ t,z t≠1) :
    (∏ i : Fin e,(z (classes i)-1)/64)*
      MvPolynomial.eval (fun t => transform (z t)) (classPolynomial g classes)=
      ∑ c : VertexColors v,∏ i : Fin e,
        if c (g.left i)=c (g.right i) then z (classes i) else 1 := by
  simp only [classPolynomial,MvPolynomial.eval_sum,MvPolynomial.eval_prod,
    MvPolynomial.eval_add,MvPolynomial.eval_sub,MvPolynomial.eval_X,
    map_one,MvPolynomial.eval_C,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact transformed_factor g c i _ (hz _)

#print axioms kronecker_identity
#print axioms weighted_partition

def weightedScore {v e : Nat} (g : EdgeList v e) (classes : Fin e → Fin 7)
    (w : Fin 7 → Int) (c : VertexColors v) : Int :=
  ∑ i : Fin e,if c (g.left i)=c (g.right i) then w (classes i) else 0

theorem product_powers {α : Type*} (s : Finset α) (a : α → Int)
    (x : Rat) (hx : x≠0) : (∏ i ∈ s,x^(a i))=x^(∑ i ∈ s,a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add₀ hx]

/-- Negative source weights are handled as integer powers; this identity
alone makes no assertion about a coefficient-decoding algorithm. -/
theorem weighted_score_partition {v e : Nat} (g : EdgeList v e)
    (classes : Fin e → Fin 7) (w : Fin 7 → Int) (x : Rat) (hx : x≠0)
    (hw : ∀ t,x^(w t)≠1) :
    (∏ i : Fin e,(x^(w (classes i))-1)/64)*
      MvPolynomial.eval (fun t => transform (x^(w t))) (classPolynomial g classes)=
      ∑ c : VertexColors v,x^(weightedScore g classes w c) := by
  rw [weighted_partition g classes (fun t => x^(w t)) hw]
  apply Finset.sum_congr rfl
  intro c _
  unfold weightedScore
  rw [← product_powers _ _ x hx]
  apply Finset.prod_congr rfl
  intro i _
  split_ifs <;> simp

#print axioms weighted_score_partition

theorem totalDegree_le {v e : Nat} (g : EdgeList v e) (classes : Fin e → Fin 7) :
    (classPolynomial g classes).totalDegree≤e := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro c _
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ i : Fin e,(1 : Nat) := by
      apply Finset.sum_le_sum
      intro i _
      have he : MvPolynomial.X (classes i)-1+MvPolynomial.C (64*delta g c i)=
          MvPolynomial.X (classes i)+MvPolynomial.C (64*delta g c i-1) := by simp; ring
      rw [he]
      exact (MvPolynomial.totalDegree_add _ _).trans (by simp only [MvPolynomial.totalDegree_X,MvPolynomial.totalDegree_C]; decide)
    _ = e := by simp

/-- At seven fixed classes this uses (e+1)^7 coefficient slots. -/
theorem decode_class_polynomial {v e : Nat} (g : EdgeList v e)
    (classes : Fin e → Fin 7) (he : 0<e) (z : Fin 7 → Rat) :
    MvPolynomial.eval z (classPolynomial g classes)=
      ∑ d : Fin 7 → Fin (e+1),
        (ClassedSubdivision.encodedPolynomial g classes (e+1)).coeff
          (KroneckerCoefficient.exponent (e+1) (KroneckerCoefficient.digits d))*
          ∏ i : Fin 7,z i^(d i).val := by
  have hp : ∀ f ∈ (classPolynomial g classes).support,∀ i,f i<e+1 := by
    intro f hf i
    have h := (MvPolynomial.monomial_le_degreeOf i hf).trans
      ((MvPolynomial.degreeOf_le_totalDegree _ i).trans (totalDegree_le g classes))
    omega
  have h := KroneckerCoefficient.decoded_eval (e+1) (by omega)
    (classPolynomial g classes) hp z
  simpa only [KroneckerCoefficient.encode,kronecker_identity] using h

#print axioms totalDegree_le
#print axioms decode_class_polynomial

def interpolateCounts (e : Nat) (answers : Fin (e*(e+1)^6+1) → Rat) : Polynomial Rat :=
  Lagrange.interpolate Finset.univ (fun i => ClassedSubdivision.node i.val)
    (fun i => (64 : Rat)^e*answers i)

def decodeCounts (e : Nat) (z : Fin 7 → Rat)
    (answers : Fin (e*(e+1)^6+1) → Rat) : Rat :=
  ∑ d : Fin 7 → Fin (e+1),
    (interpolateCounts e answers).coeff
      (KroneckerCoefficient.exponent (e+1) (KroneckerCoefficient.digits d))*
      ∏ i : Fin 7,z i^(d i).val

theorem decode_counts_correct {v e : Nat} (g : EdgeList v e)
    (classes : Fin e → Fin 7) (he : 0<e) (z : Fin 7 → Rat) :
    decodeCounts e z (fun i => (ClassedSubdivision.count g classes (e+1) (i.val+1) : Rat))=
      MvPolynomial.eval z (classPolynomial g classes) := by
  rw [decode_class_polynomial g classes he z,ClassedSubdivision.exact_interpolation]
  rfl

theorem weighted_score_from_counts {v e : Nat} (g : EdgeList v e)
    (classes : Fin e → Fin 7) (he : 0<e) (w : Fin 7 → Int) (x : Rat) (hx : x≠0)
    (hw : ∀ t,x^(w t)≠1) :
    (∏ i : Fin e,(x^(w (classes i))-1)/64)*
      decodeCounts e (fun t => transform (x^(w t)))
        (fun i => (ClassedSubdivision.count g classes (e+1) (i.val+1) : Rat))=
      ∑ c : VertexColors v,x^(weightedScore g classes w c) := by
  rw [decode_counts_correct g classes he]
  exact weighted_score_partition g classes w x hx hw

#print axioms decode_counts_correct
#print axioms weighted_score_from_counts

/-- Exact coloring counts of polynomially many even subdivisions determine
the weighted score decision problem. Runtime and embedding are not asserted here. -/
theorem decide_score_from_counts {v e : Nat} (g : EdgeList v e)
    (classes : Fin e → Fin 7) (he : 0<e) (w : Fin 7 → Int) (K : Int)
    (x : Rat) (hx : 1<x) (hcard : (64 : Rat)^v<x) (hw : ∀ t,w t≠0) :
    (x^K≤(∏ i : Fin e,(x^(w (classes i))-1)/64)*
      decodeCounts e (fun t => transform (x^(w t)))
        (fun i => (ClassedSubdivision.count g classes (e+1) (i.val+1) : Rat))) ↔
      ∃ c : VertexColors v,K≤weightedScore g classes w c := by
  have hx0 : 0<x := lt_trans (by norm_num) hx
  have hp : ∀ t,x^(w t)≠1 := by
    intro t ht
    exact hw t ((zpow_eq_one_iff_right₀ hx0.le (ne_of_gt hx)).mp ht)
  rw [weighted_score_from_counts g classes he w x (ne_of_gt hx0) hp]
  apply WeightedScoreThreshold.partition_threshold _ K x hx
  simpa only [VertexColors,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using hcard

#print axioms decide_score_from_counts
end ClassedWeightEvaluation
