import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Tactic.Abel

/-!
# Polynomial isolation in a prescribed angular hierarchy

This file proves the algebraic degree and trailing-order separation in
the hierarchical dipole construction of the accompanying paper. It does not assume a soft theorem
or identify an amplitude coefficient.
-/

noncomputable section

namespace AngularHierarchy
open Polynomial

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Adjoining the new monomial makes the degree exactly the new exponent. -/
theorem step_natDegree (p : R[X]) (k : ℕ) (hp : p.natDegree < k) :
    (p + X^k).natDegree = k := by
  rw [natDegree_add_eq_right_of_natDegree_lt (by simpa using hp)]
  simp

omit [Nontrivial R] in
/-- The selected parent has exactly the prescribed polynomial difference. -/
theorem selected_difference (p : R[X]) (k : ℕ) : p + X^k - p = X^k := by
  abel

omit [Nontrivial R] in
/-- A different earlier polynomial leaves a nonzero coefficient below the new
exponent, and the new-vs-old difference still has exact degree k. -/
theorem unselected_coefficient (p q : R[X]) (k : ℕ)
    (hp : p.natDegree < k) (hq : q.natDegree < k) (hpq : p ≠ q) :
    ∃ d < k, (p + X^k - q).coeff d ≠ 0 := by
  have hd : (p-q).natDegree < k :=
    lt_of_le_of_lt (natDegree_sub_le p q) (max_lt hp hq)
  refine ⟨(p-q).natDegree, hd, ?_⟩
  have hc : (p-q).coeff (p-q).natDegree ≠ 0 := by
    rw [coeff_natDegree, leadingCoeff_ne_zero]
    exact sub_ne_zero.mpr hpq
  simpa only [coeff_sub, coeff_add, coeff_X_pow, if_neg (ne_of_lt hd), add_zero] using hc

omit [Nontrivial R] in
/-- Every unselected earlier denominator has order strictly below k. -/
theorem unselected_trailingDegree (p q : R[X]) (k : ℕ)
    (hp : p.natDegree < k) (hq : q.natDegree < k) (hpq : p ≠ q) :
    (p + X^k - q).natTrailingDegree < k := by
  obtain ⟨d, hd, hc⟩ := unselected_coefficient p q k hp hq hpq
  exact lt_of_le_of_lt (natTrailingDegree_le_of_ne_zero hc) hd

theorem step_difference_natDegree (p q : R[X]) (k : ℕ)
    (hp : p.natDegree < k) (hq : q.natDegree < k) :
    (p + X^k - q).natDegree = k := by
  have he : p + X^k - q = (p-q) + X^k := by abel
  rw [he]
  exact step_natDegree (p-q) k
    (lt_of_le_of_lt (natDegree_sub_le p q) (max_lt hp hq))

section Recursive
variable {H : Type*}

/-- At stage k, a parent is either a hard label or one of the k earlier soft
labels. Soft label k corresponds to exponent k+1 in the candidate. -/
def softCoordinate (hard : H → R) (parent : ∀ k : ℕ, H ⊕ Fin k) (k : ℕ) : R[X] :=
  (match parent k with
    | Sum.inl h => C (hard h)
    | Sum.inr j => softCoordinate hard parent j.val) + X^(k+1)
termination_by k

/-- Every soft polynomial has exact degree equal to its (one-based) label. -/
theorem softCoordinate_natDegree (hard : H → R) (parent : ∀ k : ℕ, H ⊕ Fin k)
    (k : ℕ) : (softCoordinate hard parent k).natDegree = k+1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [softCoordinate]
    apply step_natDegree
    split
    · simp
    · rename_i j hj
      rw [ih j.val j.isLt]
      omega

/-- Coordinate of any hard or soft label in the unbounded family. -/
def coordinate (hard : H → R) (parent : ∀ k : ℕ, H ⊕ Fin k) : H ⊕ ℕ → R[X]
  | Sum.inl h => C (hard h)
  | Sum.inr k => softCoordinate hard parent k

/-- Distinct hard constants imply all hard and soft coordinate polynomials are
pairwise distinct, at arbitrary family size. -/
theorem coordinate_injective (hard : H → R) (parent : ∀ k : ℕ, H ⊕ Fin k)
    (hh : Function.Injective hard) : Function.Injective (coordinate hard parent) := by
  intro a b he
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have hab : hard a = hard b := C_injective he
      exact congrArg Sum.inl (hh hab)
    | inr b =>
      have hd := congrArg Polynomial.natDegree he
      simp only [coordinate, natDegree_C, softCoordinate_natDegree] at hd
      omega
  | inr a =>
    cases b with
    | inl b =>
      have hd := congrArg Polynomial.natDegree he
      simp only [coordinate, natDegree_C, softCoordinate_natDegree] at hd
      omega
    | inr b =>
      have hd := congrArg Polynomial.natDegree he
      simp only [coordinate, softCoordinate_natDegree] at hd
      exact congrArg Sum.inr (by omega : a = b)

/-- Restriction of the family to labels available before stage k. -/
def earlierCoordinate (hard : H → R) (parent : ∀ k : ℕ, H ⊕ Fin k)
    {k : ℕ} : H ⊕ Fin k → R[X]
  | Sum.inl h => C (hard h)
  | Sum.inr j => softCoordinate hard parent j.val

theorem earlierCoordinate_natDegree_lt (hard : H → R) (parent : ∀ k : ℕ, H ⊕ Fin k)
    {k : ℕ} (i : H ⊕ Fin k) : (earlierCoordinate hard parent i).natDegree < k+1 := by
  cases i with
  | inl h => simp [earlierCoordinate]
  | inr j =>
    simp only [earlierCoordinate, softCoordinate_natDegree]
    exact Nat.add_lt_add_right j.isLt 1

omit [Nontrivial R] in
theorem softCoordinate_eq (hard : H → R) (parent : ∀ k : ℕ, H ⊕ Fin k) (k : ℕ) :
    softCoordinate hard parent k = earlierCoordinate hard parent (parent k) + X^(k+1) := by
  rw [softCoordinate]
  cases parent k <;> rfl

theorem earlierCoordinate_injective (hard : H → R) (parent : ∀ k : ℕ, H ⊕ Fin k)
    (hh : Function.Injective hard) (k : ℕ) :
    Function.Injective (earlierCoordinate hard parent (k := k)) := by
  intro a b he
  have hcoord : coordinate hard parent (a.map id Fin.val) =
      coordinate hard parent (b.map id Fin.val) := by
    cases a <;> cases b <;> exact he
  have hm := coordinate_injective hard parent hh hcoord
  cases a <;> cases b <;> simp_all
  exact Fin.ext hm

omit [Nontrivial R] in
/-- The selected parent denominator is exactly X^(k+1). -/
theorem recursive_selected_difference (hard : H → R) (parent : ∀ k : ℕ, H ⊕ Fin k)
    (k : ℕ) : softCoordinate hard parent k - earlierCoordinate hard parent (parent k) =
    X^(k+1) := by
  rw [softCoordinate_eq]
  exact selected_difference _ _

/-- Every unselected earlier denominator has a nonzero coefficient below the
selected exponent. This holds uniformly for every stage of the recursive family. -/
theorem recursive_unselected_coefficient (hard : H → R) (parent : ∀ k : ℕ, H ⊕ Fin k)
    (hh : Function.Injective hard) (k : ℕ) (i : H ⊕ Fin k) (hi : parent k ≠ i) :
    ∃ d < k+1, (softCoordinate hard parent k - earlierCoordinate hard parent i).coeff d ≠ 0 := by
  rw [softCoordinate_eq]
  exact unselected_coefficient _ _ _
    (earlierCoordinate_natDegree_lt hard parent (parent k))
    (earlierCoordinate_natDegree_lt hard parent i)
    (fun he => hi (earlierCoordinate_injective hard parent hh k he))

/-- The strict trailing-order inequality underlying unwanted-parent suppression. -/
theorem recursive_unselected_trailingDegree (hard : H → R) (parent : ∀ k : ℕ, H ⊕ Fin k)
    (hh : Function.Injective hard) (k : ℕ) (i : H ⊕ Fin k) (hi : parent k ≠ i) :
    (softCoordinate hard parent k - earlierCoordinate hard parent i).natTrailingDegree < k+1 := by
  obtain ⟨d, hd, hc⟩ := recursive_unselected_coefficient hard parent hh k i hi
  exact lt_of_le_of_lt (natTrailingDegree_le_of_ne_zero hc) hd

/-- Every new-vs-earlier difference has exact degree k+1 and is nonzero. -/
theorem recursive_difference_natDegree (hard : H → R) (parent : ∀ k : ℕ, H ⊕ Fin k)
    (k : ℕ) (i : H ⊕ Fin k) :
    (softCoordinate hard parent k - earlierCoordinate hard parent i).natDegree = k+1 := by
  rw [softCoordinate_eq]
  exact step_difference_natDegree _ _ _
    (earlierCoordinate_natDegree_lt hard parent (parent k))
    (earlierCoordinate_natDegree_lt hard parent i)

theorem recursive_difference_ne_zero (hard : H → R) (parent : ∀ k : ℕ, H ⊕ Fin k)
    (k : ℕ) (i : H ⊕ Fin k) :
    softCoordinate hard parent k - earlierCoordinate hard parent i ≠ 0 := by
  intro hz
  have hd := recursive_difference_natDegree hard parent k i
  rw [hz, natDegree_zero] at hd
  omega

/-- The selected difference has trailing order exactly equal to the new exponent. -/
theorem recursive_selected_trailingDegree (hard : H → R) (parent : ∀ k : ℕ, H ⊕ Fin k)
    (k : ℕ) :
    (softCoordinate hard parent k - earlierCoordinate hard parent (parent k)).natTrailingDegree =
      k+1 := by
  rw [recursive_selected_difference, natTrailingDegree_X_pow]

/-- Degree bound for the entire prefix with m soft emitters. -/
theorem prefix_natDegree_le (hard : H → R) (parent : ∀ k : ℕ, H ⊕ Fin k)
    (m : ℕ) (i : H ⊕ Fin m) : (earlierCoordinate hard parent i).natDegree ≤ m := by
  exact Nat.lt_succ_iff.mp (earlierCoordinate_natDegree_lt hard parent i)

/-- Every pair difference in a finite prefix is nonzero. -/
theorem prefix_pair_ne_zero (hard : H → R) (parent : ∀ k : ℕ, H ⊕ Fin k)
    (hh : Function.Injective hard) (m : ℕ) (i j : H ⊕ Fin m) (hij : i ≠ j) :
    earlierCoordinate hard parent i - earlierCoordinate hard parent j ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  exact hij (earlierCoordinate_injective hard parent hh m he)

/-- Polynomial product of the z and w pair differences; the physical chiral
pair invariant differs from this by the fixed nonzero scalar 2. -/
def pairPolynomial (hardZ hardW : H → R)
    (parentZ parentW : ∀ k : ℕ, H ⊕ Fin k) {m : ℕ} (i j : H ⊕ Fin m) : R[X] :=
  (earlierCoordinate hardZ parentZ i - earlierCoordinate hardZ parentZ j) *
  (earlierCoordinate hardW parentW i - earlierCoordinate hardW parentW j)

/-- The pair-difference product has degree at most 2m. -/
theorem pairPolynomial_natDegree_le (hardZ hardW : H → R)
    (parentZ parentW : ∀ k : ℕ, H ⊕ Fin k) (m : ℕ) (i j : H ⊕ Fin m) :
    (pairPolynomial hardZ hardW parentZ parentW i j).natDegree ≤ 2*m := by
  unfold pairPolynomial
  apply le_trans (natDegree_mul_le ..)
  have hz : (earlierCoordinate hardZ parentZ i -
      earlierCoordinate hardZ parentZ j).natDegree ≤ m := by
    exact le_trans (natDegree_sub_le ..) (max_le
      (prefix_natDegree_le hardZ parentZ m i) (prefix_natDegree_le hardZ parentZ m j))
  have hw : (earlierCoordinate hardW parentW i -
      earlierCoordinate hardW parentW j).natDegree ≤ m := by
    exact le_trans (natDegree_sub_le ..) (max_le
      (prefix_natDegree_le hardW parentW m i) (prefix_natDegree_le hardW parentW m j))
  omega

/-- Over a domain (including Gaussian rationals), the two independent parent
hierarchies give a nonzero pair product for every pair of distinct labels. -/
theorem pairPolynomial_ne_zero [IsDomain R] (hardZ hardW : H → R)
    (parentZ parentW : ∀ k : ℕ, H ⊕ Fin k)
    (hz : Function.Injective hardZ) (hw : Function.Injective hardW)
    (m : ℕ) (i j : H ⊕ Fin m) (hij : i ≠ j) :
    pairPolynomial hardZ hardW parentZ parentW i j ≠ 0 := by
  exact mul_ne_zero (prefix_pair_ne_zero hardZ parentZ hz m i j hij)
    (prefix_pair_ne_zero hardW parentW hw m i j hij)

end Recursive

end AngularHierarchy

#print axioms AngularHierarchy.step_natDegree
#print axioms AngularHierarchy.unselected_coefficient
#print axioms AngularHierarchy.unselected_trailingDegree
#print axioms AngularHierarchy.step_difference_natDegree

#print axioms AngularHierarchy.softCoordinate_natDegree
#print axioms AngularHierarchy.coordinate_injective
#print axioms AngularHierarchy.recursive_selected_difference
#print axioms AngularHierarchy.recursive_unselected_coefficient
#print axioms AngularHierarchy.recursive_unselected_trailingDegree
#print axioms AngularHierarchy.recursive_difference_natDegree
#print axioms AngularHierarchy.recursive_difference_ne_zero

#print axioms AngularHierarchy.recursive_selected_trailingDegree
#print axioms AngularHierarchy.prefix_natDegree_le
#print axioms AngularHierarchy.prefix_pair_ne_zero
#print axioms AngularHierarchy.pairPolynomial_natDegree_le
#print axioms AngularHierarchy.pairPolynomial_ne_zero
