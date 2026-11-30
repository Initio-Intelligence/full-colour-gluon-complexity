import GluonHardness.PathTransfer
import Mathlib.LinearAlgebra.Lagrange

/-!
# Global even-path substitution and polynomial recovery

A finite endpoint edge list permits loops and parallel edges. A subdivision
coloring consists of original vertex colors and independent proper path
colorings on each edge, with the specified endpoints.
-/

noncomputable section
namespace SubdivisionInterpolation
open Polynomial
open scoped BigOperators

structure EdgeList (v e : ℕ) where
  left : Fin e → Fin v
  right : Fin e → Fin v

variable {v e : ℕ}

abbrev VertexColors (v : ℕ) := Fin v → Fin 64

/-- Actual global colorings after replacing each edge by an independent l-edge
path. The dependent product enforces the endpoint colors of each path. -/
abbrev SubdivisionColorings (g : EdgeList v e) (l : ℕ) :=
  Σ c : VertexColors v, ∀ i : Fin e,
    PathTransfer.EndpointColorings 64 l (c (g.left i)) (c (g.right i))

def subdivisionCount (g : EdgeList v e) (l : ℕ) : ℕ :=
  Fintype.card (SubdivisionColorings g l)

/-- Product-sum decomposition derived from the cardinality of the actual
sigma/pi coloring type, followed by the proved path transfer theorem. -/
theorem subdivisionCount_transfer (g : EdgeList v e) (l : ℕ) :
    (subdivisionCount g l : ℚ) = ∑ c : VertexColors v, ∏ i : Fin e,
      (PathTransfer.adjacency 64 ^ l) (c (g.left i)) (c (g.right i)) := by
  unfold subdivisionCount
  simp only [Fintype.card_sigma, Fintype.card_pi, Nat.cast_sum, Nat.cast_prod]
  change (∑ c : VertexColors v, ∏ i : Fin e,
    (PathTransfer.pathColoringCount 64 l (c (g.left i)) (c (g.right i)) : ℚ)) = _
  simp_rw [PathTransfer.pathColoringCount_eq_power]

def delta (g : EdgeList v e) (c : VertexColors v) (i : Fin e) : ℚ :=
  if c (g.left i) = c (g.right i) then 1 else 0

/-- One edge's Potts factor. -/
def edgeFactor (g : EdgeList v e) (c : VertexColors v) (i : Fin e) : ℚ[X] :=
  if c (g.left i) = c (g.right i) then 1+X else 1

/-- Actual color-assignment partition polynomial, defined without a graph
subset expansion or a subdivision identity as an assumption. -/
def pottsPolynomial (g : EdgeList v e) : ℚ[X] :=
  ∑ c : VertexColors v, ∏ i : Fin e, edgeFactor g c i

theorem eval_edgeFactor (g : EdgeList v e) (c : VertexColors v) (i : Fin e) (x : ℚ) :
    (edgeFactor g c i).eval x = 1+x*delta g c i := by
  unfold edgeFactor delta
  split <;> simp

theorem eval_pottsPolynomial (g : EdgeList v e) (x : ℚ) :
    (pottsPolynomial g).eval x =
      ∑ c : VertexColors v, ∏ i : Fin e, (1+x*delta g c i) := by
  simp only [pottsPolynomial, eval_finsetSum, eval_prod, eval_edgeFactor]

theorem edgeFactor_natDegree_le (g : EdgeList v e) (c : VertexColors v) (i : Fin e) :
    (edgeFactor g c i).natDegree ≤ 1 := by
  unfold edgeFactor
  split
  · exact natDegree_add_le_of_degree_le (by simp) (by simp)
  · simp

theorem pottsPolynomial_natDegree_le (g : EdgeList v e) :
    (pottsPolynomial g).natDegree ≤ e := by
  unfold pottsPolynomial
  apply natDegree_sum_le_of_forall_le
  intro c hc
  apply le_trans (natDegree_prod_le _ _)
  calc
    (∑ i : Fin e, (edgeFactor g c i).natDegree) ≤ ∑ _i : Fin e, 1 :=
      Finset.sum_le_sum (fun i hi => edgeFactor_natDegree_le g c i)
    _ = e := by simp

/-- Full simultaneous even-path substitution, for arbitrary finite edge lists. -/
theorem even_subdivision_identity (g : EdgeList v e) (j : ℕ) (hj : 0 < j) :
    (subdivisionCount g (2*j) : ℚ) =
      PathTransfer.evenAlpha j ^ e *
        (pottsPolynomial g).eval (PathTransfer.effectiveNode j) := by
  rw [subdivisionCount_transfer, eval_pottsPolynomial]
  have ha : PathTransfer.evenAlpha j ≠ 0 := ne_of_gt (PathTransfer.evenAlpha_pos j hj)
  have hf (d : ℚ) : PathTransfer.evenAlpha j + d =
      PathTransfer.evenAlpha j * (1+PathTransfer.effectiveNode j*d) := by
    unfold PathTransfer.effectiveNode
    field_simp
  simp_rw [PathTransfer.even_transfer]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    PathTransfer.allOnes, mul_one]
  change (∑ c : VertexColors v, ∏ i : Fin e, (PathTransfer.evenAlpha j + delta g c i)) = _
  simp_rw [hf]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.mul_sum]

def IsProper (g : EdgeList v e) (c : VertexColors v) : Prop :=
  ∀ i : Fin e, c (g.left i) ≠ c (g.right i)

instance (g : EdgeList v e) (c : VertexColors v) : Decidable (IsProper g c) :=
  inferInstanceAs (Decidable (∀ i : Fin e, c (g.left i) ≠ c (g.right i)))

abbrev ProperColorings (g : EdgeList v e) := {c : VertexColors v // IsProper g c}

def properColoringCount (g : EdgeList v e) : ℕ := Fintype.card (ProperColorings g)

/-- At -1 the edge product is precisely the indicator of a proper coloring. -/
theorem minus_one_product (g : EdgeList v e) (c : VertexColors v) :
    (∏ i : Fin e, (1+(-1 : ℚ)*delta g c i)) = if IsProper g c then 1 else 0 := by
  classical
  by_cases hc : IsProper g c
  · rw [if_pos hc]
    apply Finset.prod_eq_one
    intro i hi
    simp [delta, hc i]
  · rw [if_neg hc]
    have he : ∃ i : Fin e, c (g.left i) = c (g.right i) := by
      simpa only [IsProper, not_forall, not_not] using hc
    obtain ⟨i, hi⟩ := he
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [delta, hi]

/-- Evaluation at -1 is the actual number of original proper 64-colorings. -/
theorem eval_minus_one_eq_proper_count (g : EdgeList v e) :
    (pottsPolynomial g).eval (-1) = (properColoringCount g : ℚ) := by
  rw [eval_pottsPolynomial]
  simp_rw [minus_one_product]
  simp [properColoringCount, Fintype.card_subtype]

/-- The e+1 sampling nodes use actual positive even lengths 2,...,2(e+1). -/
def sampleNode (e : ℕ) (i : Fin (e+1)) : ℚ := PathTransfer.effectiveNode (i.val+1)

theorem sampleNode_injective (e : ℕ) : Function.Injective (sampleNode e) := by
  intro i j hij
  have h := PathTransfer.effectiveNode_injective hij
  exact Fin.ext (by simpa using h)

theorem sampleNode_pos (e : ℕ) (i : Fin (e+1)) : 0 < sampleNode e i :=
  PathTransfer.effectiveNode_pos (i.val+1) (by omega)

/-- Samples are obtained by rescaling the actual global subdivision counts. -/
def sampleValue (g : EdgeList v e) (i : Fin (e+1)) : ℚ :=
  (subdivisionCount g (2*(i.val+1)) : ℚ) / PathTransfer.evenAlpha (i.val+1)^e

theorem sampleValue_eq_eval (g : EdgeList v e) (i : Fin (e+1)) :
    sampleValue g i = (pottsPolynomial g).eval (sampleNode e i) := by
  unfold sampleValue sampleNode
  rw [even_subdivision_identity g (i.val+1) (by omega)]
  have ha : PathTransfer.evenAlpha (i.val+1)^e ≠ 0 :=
    pow_ne_zero e (ne_of_gt (PathTransfer.evenAlpha_pos (i.val+1) (by omega)))
  field_simp

theorem degree_lt_node_count (p : ℚ[X]) (hp : p.natDegree ≤ e) :
    p.degree < (Finset.univ : Finset (Fin (e+1))).card := by
  simp only [Finset.card_univ, Fintype.card_fin]
  apply lt_of_le_of_lt (degree_le_natDegree (p := p))
  exact_mod_cast (Nat.lt_succ_of_le hp)

/-- Explicit exact reconstruction from the e+1 actual subdivision counts. -/
theorem pottsPolynomial_eq_interpolate (g : EdgeList v e) :
    pottsPolynomial g = Lagrange.interpolate Finset.univ (sampleNode e) (sampleValue g) := by
  apply Lagrange.eq_interpolate_of_eval_eq
  · exact (sampleNode_injective e).injOn
  · exact degree_lt_node_count _ (pottsPolynomial_natDegree_le g)
  · intro i hi
    exact (sampleValue_eq_eval g i).symm

/-- These samples uniquely specify the graph polynomial among degree-at-most-e
rational polynomials. -/
theorem polynomial_unique_of_samples (g : EdgeList v e) (p : ℚ[X])
    (hp : p.natDegree ≤ e)
    (hs : ∀ i : Fin (e+1), p.eval (sampleNode e i) = sampleValue g i) :
    p = pottsPolynomial g := by
  rw [pottsPolynomial_eq_interpolate]
  apply Lagrange.eq_interpolate_of_eval_eq
  · exact (sampleNode_injective e).injOn
  · exact degree_lt_node_count p hp
  · intro i hi
    exact hs i

/-- Original proper-coloring counts are recovered by evaluating that exact
interpolant at -1. No sign selection or approximation premise is required. -/
theorem recover_properColoringCount (g : EdgeList v e) :
    (properColoringCount g : ℚ) =
      (Lagrange.interpolate Finset.univ (sampleNode e) (sampleValue g)).eval (-1) := by
  rw [← pottsPolynomial_eq_interpolate, eval_minus_one_eq_proper_count]

end SubdivisionInterpolation

#print axioms SubdivisionInterpolation.subdivisionCount_transfer
#print axioms SubdivisionInterpolation.pottsPolynomial_natDegree_le
#print axioms SubdivisionInterpolation.even_subdivision_identity
#print axioms SubdivisionInterpolation.eval_minus_one_eq_proper_count

#print axioms SubdivisionInterpolation.sampleNode_injective
#print axioms SubdivisionInterpolation.sampleNode_pos
#print axioms SubdivisionInterpolation.sampleValue_eq_eval
#print axioms SubdivisionInterpolation.pottsPolynomial_eq_interpolate
#print axioms SubdivisionInterpolation.polynomial_unique_of_samples
#print axioms SubdivisionInterpolation.recover_properColoringCount
