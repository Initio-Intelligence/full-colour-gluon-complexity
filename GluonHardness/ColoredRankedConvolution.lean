import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! Ranked zeta multiplication and inversion on the Boolean interval of each
colored partial assignment. Different colors of a leg have no common upper
assignment, while repeated equal colors are rejected by the degree test. -/
namespace ColoredRankedConvolution
open Finset Polynomial
open scoped BigOperators
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

def zeta (f : Finset I → R) (x : Finset I) : R :=
  ∑ a : Finset I, if a ⊆ x then f a else 0

def mobius (F : Finset I → R) (x : Finset I) : R :=
  ∑ u ∈ x.powerset, (-1 : R)^u.card * F (x \ u)

private theorem kernel (s x : Finset I) :
    (∑ u ∈ x.powerset, if s ⊆ x \ u then (-1 : R)^u.card else 0) =
      if s = x then 1 else 0 := by
  classical
  by_cases hs : s ⊆ x
  · have hf : x.powerset.filter (fun u => s ⊆ x \ u) = (x \ s).powerset := by
      ext u
      simp only [mem_filter, mem_powerset, subset_iff, mem_sdiff] at *
      grind
    rw [← sum_filter, hf]
    have h := congrArg (fun z : ℤ => (z : R)) (sum_powerset_neg_one_pow_card (x := x \ s))
    push_cast at h
    by_cases he : s=x
    · subst x; simp
    · have hn : x \ s ≠ ∅ := fun h => he (Subset.antisymm hs (sdiff_eq_empty_iff_subset.mp h))
      simpa [hn,he] using h
  · have hh (u : Finset I) : ¬s ⊆ x \ u := fun h => hs (h.trans sdiff_subset)
    simp [hh, show s≠x from fun h => hs h.le]

theorem mobius_zeta (f : Finset I → R) (x : Finset I) : mobius (zeta f) x = f x := by
  classical
  unfold mobius zeta
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  have h (s : Finset I) :
      (∑ u ∈ x.powerset, if s ⊆ x \ u then (-1 : R)^u.card * f s else 0) =
        (if s=x then 1 else 0) * f s := by
    rw [← kernel, Finset.sum_mul]
    simp only [ite_mul, zero_mul]
  simp [h]

def cover (f g : Finset I → R) (x : Finset I) : R :=
  ∑ a : Finset I, ∑ b : Finset I, if a ∪ b=x then f a*g b else 0

theorem zeta_cover (f g : Finset I → R) (x : Finset I) :
    zeta (cover f g) x = zeta f x * zeta g x := by
  classical
  unfold zeta cover
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  calc
    _ = ∑ s : Finset I, ∑ a : Finset I, ∑ b : Finset I,
        if a ∪ b=s ∧ s⊆x then f a*g b else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : s⊆x <;> simp [h]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      simp [ite_and, union_subset_iff, ite_mul, mul_ite]
      split_ifs <;> rfl

noncomputable def graded (f : Finset I → R) (a : Finset I) : R[X] := monomial a.card (f a)

theorem ranked_disjoint (f g : Finset I → R) (x : Finset I) :
    (mobius (fun z => zeta (graded f) z * zeta (graded g) z) x).coeff x.card =
      ∑ a ∈ x.powerset, f a * g (x \ a) := by
  classical
  simp_rw [← zeta_cover]
  rw [mobius_zeta]
  simp only [cover, finsetSum_coeff]
  have selector (a b : Finset I) : (a ∪ b=x ∧ a.card+b.card=x.card) ↔
      a⊆x ∧ b=x \ a := by
    constructor
    · rintro ⟨rfl,hc⟩
      have hh := card_union_add_card_inter a b
      have hi : a ∩ b=∅ := card_eq_zero.mp (by omega)
      refine ⟨subset_union_left, ?_⟩
      ext i
      have hnot : i ∉ a ∩ b := by simp [hi]
      simp only [mem_sdiff, mem_union, mem_inter] at *
      tauto
    · rintro ⟨ha,rfl⟩
      exact ⟨union_sdiff_of_subset ha, by rw [card_sdiff_of_subset ha]; have := card_le_card ha; omega⟩
  have term (a b : Finset I) :
      (if a ∪ b=x then graded f a * graded g b else 0).coeff x.card =
        if a⊆x then (if b=x \ a then f a*g b else 0) else 0 := by
    have hh := selector a b
    by_cases hu : a ∪ b=x <;> by_cases hc : a.card+b.card=x.card <;>
      by_cases ha : a⊆x <;> by_cases hb : b=x \ a <;>
      simp_all [graded, monomial_mul_monomial, coeff_monomial]
  simp_rw [term]
  simp only [← Finset.ite_sum_zero, Finset.sum_ite_eq', mem_univ, ite_true]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext a
  simp

variable {A : Type*} [DecidableEq A]

/-- Coordinate order of partial assignments. -/
def below (y x : I → Option A) := ∀ i, y i = none ∨ y i=x i

def support (x : I → Option A) : Finset I := Finset.univ.filter fun i => x i ≠ none

def restrict (x : I → Option A) (a : Finset I) : I → Option A :=
  fun i => if i∈a then x i else none

def intervalEquiv (x : I → Option A) :
    {y : I → Option A // below y x} ≃ {a : Finset I // a⊆support x} where
  toFun y := ⟨support y.val, by
    intro i hi
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases y.property i with h | h
    · exact (hi h).elim
    · rwa [← h]⟩
  invFun a := ⟨restrict x a.val, by intro i; unfold restrict; split <;> simp⟩
  left_inv y := by
    apply Subtype.ext
    funext i
    change (if i∈support y.val then x i else none) = y.val i
    rcases y.property i with h | h <;> simp [support,h]
    exact Eq.symm
  right_inv a := by
    apply Subtype.ext
    ext i
    change i∈support (restrict x a.val) ↔ i∈a.val
    by_cases h : i∈a.val
    · have hx := a.property h
      simpa [support,restrict,h] using hx
    · simp [support,restrict,h]

/-- For each colored output, the top ranked coefficient enumerates exactly its
ordered disjoint subassignments. -/
theorem colored_disjoint (f g : (I → Option A) → R) (x : I → Option A) :
    (mobius (fun z => zeta (graded (fun a => f (restrict x a))) z *
        zeta (graded (fun b => g (restrict x b))) z) (support x)).coeff (support x).card =
      ∑ a ∈ (support x).powerset, f (restrict x a)*g (restrict x (support x \ a)) :=
  ranked_disjoint _ _ _

#print axioms intervalEquiv
#print axioms mobius_zeta
#print axioms colored_disjoint
end ColoredRankedConvolution
