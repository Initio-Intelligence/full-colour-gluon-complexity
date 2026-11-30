import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Proper-coloring path transfer and even-subdivision nodes

Endpoint colorings are actual walks in the complete color graph: a walk of
length l records l+1 colors, and every consecutive pair is distinct.
-/

namespace PathTransfer
open scoped BigOperators

/-- The q-by-q all-ones matrix. -/
def allOnes (q : ℕ) : Matrix (Fin q) (Fin q) ℚ := fun _ _ => 1

/-- Off-diagonal-one transfer matrix for a proper coloring step. -/
def adjacency (q : ℕ) : Matrix (Fin q) (Fin q) ℚ := allOnes q - 1

theorem adjacency_entry (q : ℕ) (a b : Fin q) :
    adjacency q a b = if a = b then 0 else 1 := by
  simp only [adjacency, allOnes, Matrix.sub_apply, Matrix.one_apply]
  split <;> norm_num

/-- Exact identification with the adjacency matrix of the complete color graph. -/
theorem adjacency_eq_complete (q : ℕ) :
    adjacency q = (⊤ : SimpleGraph (Fin q)).adjMatrix ℚ := by
  ext a b
  rw [adjacency_entry]
  simp only [SimpleGraph.adjMatrix, SimpleGraph.top_adj]
  split_ifs <;> simp_all

/-- Actual finite endpoint proper-colorings of a path of l edges. -/
abbrev EndpointColorings (q l : ℕ) (a b : Fin q) :=
  {p : (⊤ : SimpleGraph (Fin q)).Walk a b // p.length = l}

noncomputable def pathColoringCount (q l : ℕ) (a b : Fin q) : ℕ :=
  Fintype.card (EndpointColorings q l a b)

/-- The matrix power equals the finite cardinality of path colorings, using
Mathlib's proved adjacency-matrix walk-count theorem. -/
theorem pathColoringCount_eq_power (q l : ℕ) (a b : Fin q) :
    (pathColoringCount q l a b : ℚ) = (adjacency q ^ l) a b := by
  rw [adjacency_eq_complete]
  exact (SimpleGraph.adjMatrix_pow_apply_eq_card_walk l a b).symm

/-- The all-ones eigenspace has transfer eigenvalue q-1. -/
theorem allOnes_mul_adjacency (q : ℕ) :
    allOnes q * adjacency q = ((q : ℚ)-1) • allOnes q := by
  ext i j
  simp [Matrix.mul_apply, adjacency, allOnes, Matrix.sub_apply, Matrix.one_apply,
    Finset.sum_sub_distrib]

/-- Exact path-transfer formula, for every length including zero. -/
theorem adjacency_power (q : ℕ) (hq : 2 ≤ q) (l : ℕ) :
    adjacency q ^ l =
      ((((q : ℚ)-1)^l - (-1 : ℚ)^l) / q) • allOnes q +
      (-1 : ℚ)^l • (1 : Matrix (Fin q) (Fin q) ℚ) := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, ih, add_mul, Matrix.smul_mul, Matrix.smul_mul,
      allOnes_mul_adjacency, one_mul, smul_smul]
    ext i j
    simp only [adjacency, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.sub_apply, Matrix.one_apply, allOnes, pow_succ]
    split_ifs <;> field_simp <;> ring

/-- Endpoint count in the same explicit closed form. -/
theorem pathColoringCount_formula (q : ℕ) (hq : 2 ≤ q) (l : ℕ) (a b : Fin q) :
    (pathColoringCount q l a b : ℚ) =
      (((q : ℚ)-1)^l - (-1 : ℚ)^l) / q +
      (-1 : ℚ)^l * (if a = b then 1 else 0) := by
  rw [pathColoringCount_eq_power, adjacency_power q hq]
  simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, allOnes]

/-- Coefficient for q=64 and even path length 2j. -/
def evenAlpha (j : ℕ) : ℚ := ((63 : ℚ)^(2*j)-1)/64

def effectiveNode (j : ℕ) : ℚ := 1 / evenAlpha j

theorem even_transfer (j : ℕ) :
    adjacency 64 ^ (2*j) = evenAlpha j • allOnes 64 + 1 := by
  have h := adjacency_power 64 (by norm_num) (2*j)
  norm_num [evenAlpha, pow_mul] at h ⊢
  exact h

theorem even_pathColoringCount (j : ℕ) (a b : Fin 64) :
    (pathColoringCount 64 (2*j) a b : ℚ) = evenAlpha j + if a = b then 1 else 0 := by
  rw [pathColoringCount_eq_power, even_transfer]
  simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, allOnes]

theorem evenAlpha_strictMono : StrictMono evenAlpha := by
  intro i j hij
  unfold evenAlpha
  apply (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 64)).mpr
  apply sub_lt_sub_right
  exact pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 63) (by omega : 2*i < 2*j)

theorem evenAlpha_pos (j : ℕ) (hj : 0 < j) : 0 < evenAlpha j := by
  have h := evenAlpha_strictMono hj
  simpa [evenAlpha] using h

theorem effectiveNode_pos (j : ℕ) (hj : 0 < j) : 0 < effectiveNode j := by
  exact div_pos (by norm_num) (evenAlpha_pos j hj)

theorem effectiveNode_injective : Function.Injective effectiveNode := by
  intro i j hij
  apply evenAlpha_strictMono.injective
  simpa only [effectiveNode, one_div, inv_inj] using hij

theorem effectiveNode_ne {i j : ℕ} (hij : i ≠ j) : effectiveNode i ≠ effectiveNode j :=
  fun h => hij (effectiveNode_injective h)

end PathTransfer

#print axioms PathTransfer.pathColoringCount_eq_power
#print axioms PathTransfer.adjacency_power
#print axioms PathTransfer.pathColoringCount_formula
#print axioms PathTransfer.even_transfer
#print axioms PathTransfer.even_pathColoringCount
#print axioms PathTransfer.evenAlpha_pos
#print axioms PathTransfer.effectiveNode_injective
#print axioms PathTransfer.effectiveNode_pos
#print axioms PathTransfer.effectiveNode_ne
