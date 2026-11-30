import GluonHardness.Histogram
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting and grouping the fixed SU(3) histograms

This file proves finite combinatorial facts about the five eigenvalue
histograms. These statements do not assert a tensor-network oracle reduction.
-/

namespace Color.Histogram

/-- All five-component natural histograms of total `m`. -/
abbrev FixedTotal (m : ℕ) := {h : Histogram // h.total = m}

/-- The first four counts, each bounded by the total. The fifth is redundant. -/
def firstFour (m : ℕ) (h : FixedTotal m) : Fin 4 → Fin (m + 1) := fun i =>
  match i.val with
  | 0 => ⟨h.val.h1, by have ht := h.property; unfold total at ht; omega⟩
  | 1 => ⟨h.val.h20, by have ht := h.property; unfold total at ht; omega⟩
  | 2 => ⟨h.val.h27, by have ht := h.property; unfold total at ht; omega⟩
  | _ => ⟨h.val.hs, by have ht := h.property; unfold total at ht; omega⟩

theorem firstFour_injective (m : ℕ) : Function.Injective (firstFour m) := by
  intro h g he
  have h0 := congrArg Fin.val (congrFun he 0)
  have h1 := congrArg Fin.val (congrFun he 1)
  have h2 := congrArg Fin.val (congrFun he 2)
  have h3 := congrArg Fin.val (congrFun he 3)
  change h.val.h1 = g.val.h1 at h0
  change h.val.h20 = g.val.h20 at h1
  change h.val.h27 = g.val.h27 at h2
  change h.val.hs = g.val.hs at h3
  have ht := h.property
  have gt := g.property
  unfold total at ht gt
  apply Subtype.ext
  apply Histogram.ext <;> omega

noncomputable instance fixedTotalFintype (m : ℕ) : Fintype (FixedTotal m) :=
  Fintype.ofInjective (firstFour m) (firstFour_injective m)

/-- A degree-four bound on the number of histograms at every natural total. -/
theorem card_fixedTotal_le (m : ℕ) : Fintype.card (FixedTotal m) ≤ (m + 1) ^ 4 := by
  simpa [Fintype.card_pi_const] using
    Fintype.card_le_of_injective (firstFour m) (firstFour_injective m)

/-- The number of sites carrying a particular spectral label. -/
def assignmentCount {m : ℕ} (σ : Fin m → Fin 5) (j : Fin 5) : ℕ :=
  (Finset.univ.filter fun i => σ i = j).card

/-- The histogram of an arbitrary assignment of the five labels to `m` sites. -/
def ofAssignment {m : ℕ} (σ : Fin m → Fin 5) : Histogram :=
  ⟨assignmentCount σ 0, assignmentCount σ 1, assignmentCount σ 2,
    assignmentCount σ 3, assignmentCount σ 4⟩

theorem ofAssignment_total {m : ℕ} (σ : Fin m → Fin 5) :
    (ofAssignment σ).total = m := by
  change assignmentCount σ 0 + assignmentCount σ 1 + assignmentCount σ 2 +
    assignmentCount σ 3 + assignmentCount σ 4 = m
  rw [← Fin.sum_univ_five (assignmentCount σ)]
  have hc := Finset.card_eq_sum_card_fiberwise
    (f := σ) (s := Finset.univ) (t := Finset.univ) (by intro i hi; simp)
  simpa [assignmentCount] using hc.symm

/-- An assignment always determines a histogram in the correct finite set. -/
def assignmentHistogram {m : ℕ} (σ : Fin m → Fin 5) : FixedTotal m :=
  ⟨ofAssignment σ, ofAssignment_total σ⟩

/-- A histogram monomial for five arbitrary commuting weights. -/
def monomial {R : Type*} [CommMonoid R] (h : Histogram) (w : Fin 5 → R) : R :=
  w 0 ^ h.h1 * w 1 ^ h.h20 * w 2 ^ h.h27 * w 3 ^ h.hs * w 4 ^ h.ha

/-- The monomial agrees with the product over sites, proved by grouping fibers. -/
theorem monomial_ofAssignment {m : ℕ} {R : Type*} [CommMonoid R]
    (σ : Fin m → Fin 5) (w : Fin 5 → R) :
    (ofAssignment σ).monomial w = ∏ i : Fin m, w (σ i) := by
  calc
    _ = ∏ j : Fin 5, w j ^ assignmentCount σ j := by
      rw [Fin.prod_univ_five]
      rfl
    _ = ∏ j : Fin 5, ∏ i ∈ Finset.univ with σ i = j, w j := by
      simp [assignmentCount]
    _ = ∏ i : Fin m, w (σ i) := Finset.prod_fiberwise' Finset.univ σ w

/-- Sum of assignment coefficients with a fixed histogram. It does not depend on `k`. -/
noncomputable def groupedCoefficient {m : ℕ} {R : Type*} [AddCommMonoid R]
    (c : (Fin m → Fin 5) → R) (h : FixedTotal m) : R :=
  ∑ σ ∈ Finset.univ with assignmentHistogram σ = h, c σ

/-- A finite spectral sum groups exactly by histograms, for arbitrary coefficients. -/
theorem grouped_monomial_sum {m : ℕ} {R : Type*} [CommSemiring R]
    (c : (Fin m → Fin 5) → R) (w : Fin 5 → R) (k : ℕ) :
    (∑ σ : Fin m → Fin 5, c σ * (∏ i : Fin m, w (σ i)) ^ k) =
      ∑ h : FixedTotal m, groupedCoefficient c h * (h.val.monomial w) ^ k := by
  classical
  symm
  calc
    _ = ∑ h : FixedTotal m, ∑ σ ∈ Finset.univ with assignmentHistogram σ = h,
        c σ * (∏ i : Fin m, w (σ i)) ^ k := by
      apply Finset.sum_congr rfl
      intro h hh
      rw [groupedCoefficient, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro σ hσ
      have he := (Finset.mem_filter.mp hσ).2
      have hp : h.val.monomial w = ∏ i : Fin m, w (σ i) := by
        rw [← he]
        exact monomial_ofAssignment σ w
      rw [hp]
    _ = _ := Finset.sum_fiberwise Finset.univ assignmentHistogram
      (fun σ => c σ * (∏ i : Fin m, w (σ i)) ^ k)

/-- Integer eigenvalues in the certified histogram order. -/
def eigenvalueNat (j : Fin 5) : ℕ :=
  match j.val with
  | 0 => 432
  | 1 => 144
  | 2 => 176
  | 3 => 216
  | _ => 504

theorem monomial_eigenvalueNat (h : Histogram) :
    h.monomial eigenvalueNat = h.product := rfl

theorem monomial_cast_eigenvalueNat {R : Type*} [CommSemiring R] (h : Histogram) :
    h.monomial (fun j => (eigenvalueNat j : R)) = (h.product : R) := by
  simp [monomial, eigenvalueNat, product]

/-- The actual five eigenvalues give the claimed `sum_h c_h * t_h^k` identity. -/
theorem grouped_eigenvalue_sum {m : ℕ} {R : Type*} [CommSemiring R]
    (c : (Fin m → Fin 5) → R) (k : ℕ) :
    (∑ σ : Fin m → Fin 5, c σ * ∏ i : Fin m, (eigenvalueNat (σ i) : R) ^ k) =
      ∑ h : FixedTotal m, groupedCoefficient c h * (h.val.product : R) ^ k := by
  simpa only [Finset.prod_pow, monomial_cast_eigenvalueNat] using
    grouped_monomial_sum c (fun j => (eigenvalueNat j : R)) k

#print axioms firstFour_injective
#print axioms card_fixedTotal_le
#print axioms ofAssignment_total
#print axioms monomial_ofAssignment
#print axioms grouped_monomial_sum
#print axioms grouped_eigenvalue_sum

end Color.Histogram
