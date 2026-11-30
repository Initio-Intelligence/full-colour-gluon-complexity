import GluonHardness.RealBridge
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Field

/-!
# Integral evaluation of closed cubic SU(3) color graphs

The local tensor is the actual explicit `Color.G` table (G=2f). A graph is a
bijection of ordered cubic vertex ports with the two ends of its edges.
-/

noncomputable section
namespace ClosedColorGraph
open Color
open scoped BigOperators

/-- Integer coefficient after removing the possible sqrt(3) from G. -/
def integerPart (a b c : ColorIndex) : ℤ := (G a b c).1 + (G a b c).2

/-- Number of color-7 ports at a vertex. -/
def sevenCount (a b c : ColorIndex) : ℕ :=
  (if a = 7 then 1 else 0) + (if b = 7 then 1 else 0) + (if c = 7 then 1 else 0)

/-- Exhaustive kernel computation on the 8^3 actual table entries. Every entry
is integral, a single sqrt(3) multiple with exactly one 7 port, or zero. -/
theorem G_radical_pattern : ∀ a b c : ColorIndex,
    (sevenCount a b c = 0 ∧ G a b c = (integerPart a b c, 0)) ∨
    (sevenCount a b c = 1 ∧ G a b c = (0, integerPart a b c)) ∨
    (integerPart a b c = 0 ∧ G a b c = (0, 0)) := by
  decide

/-- A formula valid even for zero entries and repeated colors. -/
theorem G_real_factor (a b c : ColorIndex) :
    interpret (G a b c) = (integerPart a b c : ℝ) * Real.sqrt 3 ^ sevenCount a b c := by
  rcases G_radical_pattern a b c with ⟨hn, hg⟩ | ⟨hn, hg⟩ | ⟨hz, hg⟩
  · rw [hg, hn]
    simp [interpret]
  · rw [hg, hn]
    simp [interpret]
  · rw [hg, hz]
    simp [interpret]

/-- Closed cubic graph with ordered ports, allowing loops and multiple edges. -/
structure CubicGraph (v e : ℕ) where
  incidence : (Fin v × Fin 3) ≃ (Fin e × Fin 2)

variable {v e : ℕ}

def portColor (g : CubicGraph v e) (colors : Fin e → ColorIndex)
    (i : Fin v) (p : Fin 3) : ColorIndex := colors (g.incidence (i,p)).1

def vertexInteger (g : CubicGraph v e) (colors : Fin e → ColorIndex) (i : Fin v) : ℤ :=
  integerPart (portColor g colors i 0) (portColor g colors i 1) (portColor g colors i 2)

def vertexSevenCount (g : CubicGraph v e) (colors : Fin e → ColorIndex) (i : Fin v) : ℕ :=
  sevenCount (portColor g colors i 0) (portColor g colors i 1) (portColor g colors i 2)

def edgeSevenCount (colors : Fin e → ColorIndex) : ℕ :=
  ∑ j : Fin e, if colors j = 7 then 1 else 0

/-- Each edge has precisely two ports: the total radical exponent is even. -/
theorem total_seven_count (g : CubicGraph v e) (colors : Fin e → ColorIndex) :
    ∑ i : Fin v, vertexSevenCount g colors i = 2 * edgeSevenCount colors := by
  calc
    (∑ i : Fin v, vertexSevenCount g colors i) =
        ∑ x : Fin v × Fin 3, if colors (g.incidence x).1 = 7 then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Fin.sum_univ_three]
      rfl
    _ = ∑ y : Fin e × Fin 2, if colors y.1 = 7 then 1 else 0 :=
      g.incidence.sum_comp (fun y : Fin e × Fin 2 => if colors y.1 = 7 then (1 : ℕ) else 0)
    _ = 2 * edgeSevenCount colors := by
      rw [Fintype.sum_prod_type]
      simp only [edgeSevenCount, Fin.sum_univ_two, two_mul, Finset.sum_add_distrib]

/-- Real weight of one edge coloring, using the explicit G tensor. -/
def assignmentWeight (g : CubicGraph v e) (colors : Fin e → ColorIndex) : ℝ :=
  ∏ i : Fin v, interpret (G (portColor g colors i 0)
    (portColor g colors i 1) (portColor g colors i 2))

/-- Constructive integer value of the same coloring. -/
def integerWeight (g : CubicGraph v e) (colors : Fin e → ColorIndex) : ℤ :=
  (∏ i : Fin v, vertexInteger g colors i) * 3^edgeSevenCount colors

/-- Integrality holds coloring by coloring, before any cancellation in the sum. -/
theorem assignmentWeight_eq_integer (g : CubicGraph v e) (colors : Fin e → ColorIndex) :
    assignmentWeight g colors = (integerWeight g colors : ℝ) := by
  unfold assignmentWeight
  simp_rw [G_real_factor]
  change (∏ i : Fin v, (vertexInteger g colors i : ℝ) *
    Real.sqrt 3 ^ vertexSevenCount g colors i) = _
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_seven_count, pow_mul,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  simp [integerWeight]

/-- The closed graph contracts every edge index, summing all eight colors. -/
def realEvaluation (g : CubicGraph v e) : ℝ :=
  ∑ colors : Fin e → ColorIndex, assignmentWeight g colors

/-- Explicit integer certificate given by the finite coloring sum. -/
def integerEvaluation (g : CubicGraph v e) : ℤ :=
  ∑ colors : Fin e → ColorIndex, integerWeight g colors

/-- Every actual closed cubic G=2f tensor contraction is an integer. -/
theorem realEvaluation_eq_integer (g : CubicGraph v e) :
    realEvaluation g = (integerEvaluation g : ℝ) := by
  simp [realEvaluation, integerEvaluation, assignmentWeight_eq_integer]

theorem realEvaluation_integral (g : CubicGraph v e) :
    ∃ n : ℤ, realEvaluation g = (n : ℝ) :=
  ⟨integerEvaluation g, realEvaluation_eq_integer g⟩

/-- Evaluation with one conventional f=G/2 tensor at each vertex. -/
def fEvaluation (g : CubicGraph v e) : ℝ :=
  ∑ colors : Fin e → ColorIndex, ∏ i : Fin v,
    interpret (G (portColor g colors i 0)
      (portColor g colors i 1) (portColor g colors i 2)) / 2

/-- The f contraction lies in 2^(-v) times the integers. -/
theorem fEvaluation_eq_scaled_integer (g : CubicGraph v e) :
    fEvaluation g = (integerEvaluation g : ℝ) / (2 : ℝ)^v := by
  unfold fEvaluation
  simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_div]
  change realEvaluation g / (2 : ℝ)^v = _
  rw [realEvaluation_eq_integer]

theorem fEvaluation_lattice (g : CubicGraph v e) :
    ∃ n : ℤ, fEvaluation g = (n : ℝ) / (2 : ℝ)^v :=
  ⟨integerEvaluation g, fEvaluation_eq_scaled_integer g⟩

/-- A nonzero f graph value has an explicit absolute lattice gap. This is an
arithmetic consequence, not a claim that a specified graph value is nonzero. -/
theorem fEvaluation_nonzero_gap (g : CubicGraph v e) (hf : fEvaluation g ≠ 0) :
    1 / (2 : ℝ)^v ≤ |fEvaluation g| := by
  have hn : integerEvaluation g ≠ 0 := by
    intro hn
    apply hf
    rw [fEvaluation_eq_scaled_integer, hn]
    simp
  have hi : (1 : ℤ) ≤ |integerEvaluation g| := by
    have hp : (0 : ℤ) < |integerEvaluation g| := abs_pos.mpr hn
    omega
  have hr : (1 : ℝ) ≤ |(integerEvaluation g : ℝ)| := by exact_mod_cast hi
  have hpos : (0 : ℝ) < 2^v := pow_pos (by norm_num) v
  rw [fEvaluation_eq_scaled_integer, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right hr (le_of_lt hpos)

/-- Strict absolute approximation at half the lattice spacing recovers the
exact integer contraction by an explicit floor operation, including zero and
negative targets. -/
theorem recover_integerEvaluation (g : CubicGraph v e) (x : ℝ)
    (h : |x - fEvaluation g| < 1 / (2 : ℝ)^(v+1)) :
    Int.floor ((2 : ℝ)^v * x + 1/2) = integerEvaluation g := by
  have hp : (0 : ℝ) < 2^v := by positivity
  have hn : (2 : ℝ)^v ≠ 0 := ne_of_gt hp
  have he : (2 : ℝ)^v * x - (integerEvaluation g : ℝ) =
      (2 : ℝ)^v * (x - fEvaluation g) := by
    rw [fEvaluation_eq_scaled_integer]
    field_simp
  have hr : (2 : ℝ)^v * (1 / (2 : ℝ)^(v+1)) = 1/2 := by
    rw [pow_succ]
    field_simp
  have hh : |(2 : ℝ)^v * x - (integerEvaluation g : ℝ)| < 1/2 := by
    rw [he, abs_mul, abs_of_pos hp]
    have hm := mul_lt_mul_of_pos_left h hp
    rwa [hr] at hm
  apply Int.floor_eq_iff.mpr
  rcases abs_lt.mp hh with ⟨hl, hu⟩
  constructor <;> linarith

end ClosedColorGraph

#print axioms ClosedColorGraph.G_radical_pattern
#print axioms ClosedColorGraph.G_real_factor
#print axioms ClosedColorGraph.total_seven_count

#print axioms ClosedColorGraph.assignmentWeight_eq_integer
#print axioms ClosedColorGraph.realEvaluation_eq_integer
#print axioms ClosedColorGraph.realEvaluation_integral
#print axioms ClosedColorGraph.fEvaluation_eq_scaled_integer
#print axioms ClosedColorGraph.fEvaluation_lattice

#print axioms ClosedColorGraph.fEvaluation_nonzero_gap

#print axioms ClosedColorGraph.recover_integerEvaluation
