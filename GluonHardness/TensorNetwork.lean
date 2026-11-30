import GluonHardness.HistogramCounting

/-!
# Finite four-port tensor networks and their histogram expansion

A port map explicitly wires each local tensor index to an edge color.
Evaluation is the finite sum over all eight-color edge assignments of the
product of the local tensor entries. The expansion below is derived from
this definition, not assumed as an oracle property.
-/

namespace Color

/-- A finite wiring of `m` four-port sites to `e` edges. Repeated edge labels
allow loops and multiple edges. -/
structure TensorNetwork (m e : ℕ) where
  port : Fin m → Fin 4 → Fin e

namespace TensorNetwork

/-- A local tensor with four indices, each ranging over eight colors. -/
abbrev LocalTensor (R : Type*) := (Fin 4 → Fin 8) → R

/-- Convert a conventional four-argument tensor into the port-indexed form. -/
def ofCurried {R : Type*} (A : Fin 8 → Fin 8 → Fin 8 → Fin 8 → R) : LocalTensor R :=
  fun a => A (a 0) (a 1) (a 2) (a 3)

/-- Ordinary closed edge wiring has exactly two ports on each edge.
The algebraic identities below hold for every port map, hence also these. -/
def IsClosed {m e : ℕ} (N : TensorNetwork m e) : Prop :=
  ∀ edge : Fin e,
    (Finset.univ.filter fun q : Fin m × Fin 4 => N.port q.1 q.2 = edge).card = 2

/-- Edge colors induced on the four ports of a particular site. -/
def localColors {m e : ℕ} (N : TensorNetwork m e) (χ : Fin e → Fin 8)
    (v : Fin m) : Fin 4 → Fin 8 := fun p => χ (N.port v p)

/-- Explicit contraction, allowing a different local tensor at each site. -/
noncomputable def evaluateAt {m e : ℕ} {R : Type*} [CommSemiring R]
    (N : TensorNetwork m e) (A : Fin m → LocalTensor R) : R :=
  ∑ χ : Fin e → Fin 8, ∏ v : Fin m, A v (N.localColors χ v)

/-- Explicit contraction with the same local tensor at every site. -/
noncomputable def evaluate {m e : ℕ} {R : Type*} [CommSemiring R]
    (N : TensorNetwork m e) (A : LocalTensor R) : R :=
  N.evaluateAt (fun _ => A)

/-- A linear combination of five local tensors. -/
noncomputable def mixture {R : Type*} [CommSemiring R]
    (w : Fin 5 → R) (P : Fin 5 → LocalTensor R) : LocalTensor R :=
  fun a => ∑ j : Fin 5, w j * P j a

/-- The contraction for one assignment of a tensor label to every site. -/
noncomputable def assignmentCoefficient {m e : ℕ} {R : Type*} [CommSemiring R]
    (N : TensorNetwork m e) (P : Fin 5 → LocalTensor R) (σ : Fin m → Fin 5) : R :=
  N.evaluateAt (fun v => P (σ v))

/-- Grouped contraction coefficients; neither weights nor chain lengths occur. -/
noncomputable def histogramCoefficient {m e : ℕ} {R : Type*} [CommSemiring R]
    (N : TensorNetwork m e) (P : Fin 5 → LocalTensor R)
    (h : Histogram.FixedTotal m) : R :=
  Histogram.groupedCoefficient (N.assignmentCoefficient P) h

/-- Network multilinearity, proved by expanding the finite product of sums
and exchanging the edge-color and tensor-label sums. -/
theorem evaluate_mixture {m e : ℕ} {R : Type*} [CommSemiring R]
    (N : TensorNetwork m e) (P : Fin 5 → LocalTensor R) (w : Fin 5 → R) :
    N.evaluate (mixture w P) =
      ∑ σ : Fin m → Fin 5, N.assignmentCoefficient P σ * ∏ v : Fin m, w (σ v) := by
  classical
  unfold evaluate assignmentCoefficient evaluateAt mixture
  simp_rw [Fintype.prod_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ hσ
  simp_rw [Finset.prod_mul_distrib]
  rw [← Finset.mul_sum]
  exact mul_comm _ _

/-- Grouping the concrete network expansion by the five histogram counts. -/
theorem evaluate_mixture_grouped {m e : ℕ} {R : Type*} [CommSemiring R]
    (N : TensorNetwork m e) (P : Fin 5 → LocalTensor R) (w : Fin 5 → R) :
    N.evaluate (mixture w P) =
      ∑ h : Histogram.FixedTotal m, N.histogramCoefficient P h * h.val.monomial w := by
  rw [evaluate_mixture]
  simpa only [pow_one, histogramCoefficient] using
    Histogram.grouped_monomial_sum (N.assignmentCoefficient P) w 1

/-- The local tensor with the five actual eigenvalues raised to `k`. -/
noncomputable def spectralTensor {R : Type*} [CommSemiring R]
    (P : Fin 5 → LocalTensor R) (k : ℕ) : LocalTensor R :=
  mixture (fun j => (Histogram.eigenvalueNat j : R) ^ k) P

/-- The concrete finite contraction has the histogram expansion with bases
`432^h1 * 144^h20 * 176^h27 * 216^hs * 504^ha`. -/
theorem evaluate_spectralTensor {m e : ℕ} {R : Type*} [CommSemiring R]
    (N : TensorNetwork m e) (P : Fin 5 → LocalTensor R) (k : ℕ) :
    N.evaluate (spectralTensor P k) =
      ∑ h : Histogram.FixedTotal m,
        N.histogramCoefficient P h * (h.val.product : R) ^ k := by
  unfold spectralTensor
  rw [evaluate_mixture]
  exact Histogram.grouped_eigenvalue_sum (N.assignmentCoefficient P) k

/-- Remove the singlet (label zero) from the local sum. -/
noncomputable def withoutSinglet {R : Type*} [CommSemiring R]
    (P : Fin 5 → LocalTensor R) : LocalTensor R :=
  fun a => ∑ j ∈ Finset.univ with j ≠ 0, P j a

theorem withoutSinglet_eq_mixture {R : Type*} [CommSemiring R]
    (P : Fin 5 → LocalTensor R) :
    withoutSinglet P = mixture (fun j => if j = 0 then 0 else 1) P := by
  funext a
  simp [withoutSinglet, mixture, Finset.sum_filter, ite_mul]

/-- The weights `(0,1,1,1,1)` select exactly histograms with zero singlet count. -/
theorem monomial_withoutSinglet {R : Type*} [CommSemiring R] (h : Histogram) :
    h.monomial (fun j : Fin 5 => if j = 0 then (0 : R) else 1) =
      if h.h1 = 0 then 1 else 0 := by
  simp [Histogram.monomial, zero_pow_eq]

/-- The desired no-singlet contraction is the sum of precisely those same
histogram coefficients whose singlet count vanishes. -/
theorem evaluate_withoutSinglet {m e : ℕ} {R : Type*} [CommSemiring R]
    (N : TensorNetwork m e) (P : Fin 5 → LocalTensor R) :
    N.evaluate (withoutSinglet P) =
      ∑ h ∈ Finset.univ with h.val.h1 = 0, N.histogramCoefficient P h := by
  rw [withoutSinglet_eq_mixture, evaluate_mixture_grouped]
  simp [monomial_withoutSinglet, Finset.sum_filter, mul_ite]

/-- One set of coefficients simultaneously works for every chain exponent
and for selecting the no-singlet contraction. -/
theorem histogram_expansion_and_selection {m e : ℕ} {R : Type*} [CommSemiring R]
    (N : TensorNetwork m e) (P : Fin 5 → LocalTensor R) :
    ∃ c : Histogram.FixedTotal m → R,
      (∀ k : ℕ, N.evaluate (spectralTensor P k) =
        ∑ h : Histogram.FixedTotal m, c h * (h.val.product : R) ^ k) ∧
      N.evaluate (withoutSinglet P) =
        ∑ h ∈ Finset.univ with h.val.h1 = 0, c h := by
  refine ⟨N.histogramCoefficient P, ?_, ?_⟩
  · exact fun k => N.evaluate_spectralTensor P k
  · exact N.evaluate_withoutSinglet P

#print axioms evaluate_mixture
#print axioms evaluate_mixture_grouped
#print axioms evaluate_spectralTensor
#print axioms evaluate_withoutSinglet
#print axioms histogram_expansion_and_selection

end TensorNetwork
end Color
