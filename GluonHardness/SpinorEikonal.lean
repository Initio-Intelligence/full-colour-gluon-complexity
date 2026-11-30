import Mathlib.Data.List.Permutation
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Permutation sum of open spinor chains, including the empty chain. -/
namespace SpinorEikonal
variable {K : Type*} [Field K] {ι : Type*}

def bracket (u v : Fin 2 → K) : K := u 0 * v 1 - u 1 * v 0

theorem schouten (u v x b : Fin 2 → K) :
    bracket u v * bracket x b + bracket u b * bracket v x =
      bracket u x * bracket v b := by unfold bracket; ring

variable (s : ι → Fin 2 → K)

def path (a b : ι) : List ι → K
  | [] => (bracket (s a) (s b))⁻¹
  | y :: ys => (bracket (s a) (s y))⁻¹ * path y b ys

variable (regular : ∀ i j : ι, i ≠ j → (bracket (s i) (s j)) ≠ 0)

include regular in
theorem sum_insert (a b x : ι) (l : List ι) (ab : a ≠ b)
    (ax : a ≠ x) (xb : x ≠ b) (al : a ∉ l) (bl : b ∉ l)
    (xl : x ∉ l) (hl : l.Nodup) :
    ((l.permutations'Aux x).map (path s a b)).sum =
      (bracket (s a) (s b)) / ((bracket (s a) (s x)) * (bracket (s x) (s b))) * path s a b l := by
  induction l generalizing a with
  | nil =>
    simp only [List.permutations'Aux, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, path]
    field_simp [regular _ _ ab, regular _ _ ax, regular _ _ xb]
  | cons y l ih =>
    simp only [List.mem_cons, not_or] at al bl xl
    obtain ⟨yl, hl⟩ := List.nodup_cons.mp hl
    have htail := ih y (Ne.symm bl.1) (Ne.symm xl.1) yl bl.2 xl.2 hl
    simp only [List.permutations'Aux, List.map_cons, List.map_map, List.sum_cons]
    change ((bracket (s a) (s x)))⁻¹ * (((bracket (s x) (s y)))⁻¹ * path s y b l) +
      ((l.permutations'Aux x).map (fun t => ((bracket (s a) (s y)))⁻¹ * path s y b t)).sum = _
    rw [List.sum_map_mul_left, htail]
    simp only [path]
    have swap : (bracket (s x) (s y)) = -((bracket (s y) (s x))) := by unfold bracket; ring
    rw [swap]
    field_simp [regular _ _ ax, regular _ _ xb, regular _ _ al.1, regular _ _ (Ne.symm xl.1)]
    linear_combination -(path s y b l) * schouten (s a) (s y) (s x) (s b)

private theorem sum_flatMap_weights {α β : Type*} (l : List α) (f : α → List β) (g : β → K) :
    ((l.flatMap f).map g).sum = (l.map (fun t => ((f t).map g).sum)).sum := by
  induction l <;> simp [*]

include regular in
/-- For m internal legs the expression is [ab]^m / ([ab] times the
product of [aj][jb]). This form also gives the empty path 1/[ab]. -/
theorem permutation_sum (a b : ι) (l : List ι) (ab : a ≠ b)
    (al : a ∉ l) (bl : b ∉ l) (hl : l.Nodup) :
    (l.permutations'.map (path s a b)).sum = ((bracket (s a) (s b)))^l.length /
      ((bracket (s a) (s b)) * (l.map (fun j => (bracket (s a) (s j)) * (bracket (s j) (s b)))).prod) := by
  induction l with
  | nil => simp [path, div_eq_mul_inv]
  | cons x l ih =>
    simp only [List.mem_cons, not_or] at al bl
    obtain ⟨xl,hl⟩ := List.nodup_cons.mp hl
    rw [List.permutations', sum_flatMap_weights]
    have he : (l.permutations'.map (fun t => ((t.permutations'Aux x).map (path s a b)).sum)) =
        l.permutations'.map (fun t => (bracket (s a) (s b)) / ((bracket (s a) (s x)) * (bracket (s x) (s b))) * path s a b t) := by
      apply List.map_congr_left
      intro t ht
      have hp := List.mem_permutations'.mp ht
      exact sum_insert s regular a b x t ab al.1 (Ne.symm bl.1)
        (fun h => al.2 (hp.mem_iff.mp h)) (fun h => bl.2 (hp.mem_iff.mp h))
        (fun h => xl (hp.mem_iff.mp h)) (hp.nodup_iff.mpr hl)
    rw [he, List.sum_map_mul_left, ih al.2 bl.2 hl]
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ,
      div_eq_mul_inv, mul_inv_rev]
    ring

#print axioms schouten
#print axioms permutation_sum
end SpinorEikonal
