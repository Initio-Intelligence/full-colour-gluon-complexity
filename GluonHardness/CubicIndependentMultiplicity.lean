import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! The scalar remaining after uniform color averaging is constant on
independent sets of a fixed size in a cubic incidence graph. This module does
not assume or assert that an actual gadget tensor has already been averaged. -/
namespace CubicIndependentMultiplicity
open scoped BigOperators
set_option maxHeartbeats 400000

def selectedCount {N : Nat} (s : Fin N → Bool) : Nat :=
  (Finset.univ.filter (fun v => s v = true)).card

def touchedCount {N M : Nat} (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3))
    (s : Fin N → Bool) : Nat :=
  (Finset.univ.filter (fun e => s (ι (e,0)).1 = true ∨ s (ι (e,1)).1 = true)).card

theorem touched_eq_three_selected {N M : Nat}
    (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (s : Fin N → Bool)
    (hi : ∀e, ¬(s (ι (e,0)).1 = true ∧ s (ι (e,1)).1 = true)) :
    touchedCount ι s = 3 * selectedCount s := by
  have he (e : Fin M) :
      (if s (ι (e,0)).1 = true ∨ s (ι (e,1)).1 = true then (1 : Nat) else 0) =
      (if s (ι (e,0)).1 = true then 1 else 0) + (if s (ι (e,1)).1 = true then 1 else 0) := by
    have h := hi e
    cases h0 : s (ι (e,0)).1 <;> cases h1 : s (ι (e,1)).1 <;> simp_all
  have hs := ι.sum_comp (fun vp => if s vp.1 = true then (1 : Nat) else 0)
  simp only [Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hs
  simp only [touchedCount, selectedCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp_rw [he]
  calc
    _ = ∑v : Fin N, ((if s v = true then (1 : Nat) else 0) +
        ((if s v = true then 1 else 0) + (if s v = true then 1 else 0))) := hs
    _ = _ := by simp only [Finset.sum_add_distrib]; omega

theorem three_selected_le {N M : Nat}
    (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (s : Fin N → Bool)
    (hi : ∀e, ¬(s (ι (e,0)).1 = true ∧ s (ι (e,1)).1 = true)) :
    3 * selectedCount s ≤ M := by
  rw [← touched_eq_three_selected ι s hi]
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem product_two_values {I R : Type*} [Fintype I] [CommMonoid R]
    (p : I → Prop) [DecidablePred p] (a b : R) :
    (∏i, if p i then a else b) =
      a^(Finset.univ.filter p).card * b^(Fintype.card I-(Finset.univ.filter p).card) := by
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  congr 1
  congr 1
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) p
  simp only [Finset.card_univ] at h
  omega

theorem fixed_size_factor {N M : Nat} {R : Type*} [CommMonoid R]
    (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (s : Fin N → Bool)
    (hi : ∀e, ¬(s (ι (e,0)).1 = true ∧ s (ι (e,1)).1 = true))
    (vs vd a b : R) :
    (∏v, if s v = true then vs else vd) *
      (∏e, if s (ι (e,0)).1 = true ∨ s (ι (e,1)).1 = true then a else b) =
    (vs^selectedCount s * vd^(N-selectedCount s)) *
      (a^(3*selectedCount s) * b^(M-3*selectedCount s)) := by
  rw [product_two_values, product_two_values]
  simp only [Fintype.card_fin]
  change (vs^selectedCount s * vd^(N-selectedCount s)) *
    (a^touchedCount ι s * b^(M-touchedCount ι s)) = _
  rw [touched_eq_three_selected ι s hi]

#print axioms touched_eq_three_selected
#print axioms fixed_size_factor
end CubicIndependentMultiplicity
