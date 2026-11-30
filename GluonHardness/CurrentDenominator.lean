import GluonHardness.AngularCurrentLimit
import Mathlib.Algebra.Polynomial.BigOperators

/-! Explicit common denominators for one retained angular-current step. -/
set_option maxHeartbeats 1000000

noncomputable section
namespace Color.CurrentDenominator
open Polynomial AngularCurrentLimit SoftCurrentKernel DipoleWordBounds DepolarizationMixing
open scoped BigOperators

def exceptProduct {R : Type*} [CommMonoid R] {r : ℕ} (f : Fin r → R) (i : Fin r) : R :=
  ∏ j ∈ Finset.univ.erase i, f j

theorem exceptProduct_mul {R : Type*} [CommMonoid R] {r : ℕ} (f : Fin r → R) (i : Fin r) :
    exceptProduct f i * f i = ∏ j, f j :=
  Finset.prod_erase_mul Finset.univ f (Finset.mem_univ i)

theorem product_mul_inverse {r : ℕ} (f : Fin r → ℂ) (i : Fin r) (hi : f i ≠ 0) :
    (∏ j, f j) * (f i)⁻¹ = exceptProduct f i := by
  rw [← exceptProduct_mul f i, mul_assoc, mul_inv_cancel₀ hi, mul_one]

def denominator {r : ℕ} (Z W : Fin r → ℂ[X]) : ℂ[X] :=
  (∏ i, Z i) * (∏ i, W i)

def crossNumerator {r : ℕ} (Z W : Fin r → ℂ[X]) (i j : Fin r) : ℂ[X] :=
  exceptProduct Z i * exceptProduct W j + exceptProduct W i * exceptProduct Z j

theorem cleared_cross_kernel {r : ℕ} (Z W : Fin r → ℂ[X]) (u : ℂ)
    (hZ : ∀ i, (Z i).eval u ≠ 0) (hW : ∀ i, (W i).eval u ≠ 0) (i j : Fin r) :
    (denominator Z W).eval u *
      (((Z i).eval u)⁻¹*((W j).eval u)⁻¹ + ((W i).eval u)⁻¹*((Z j).eval u)⁻¹) =
      (crossNumerator Z W i j).eval u := by
  simp only [denominator, crossNumerator, eval_mul, eval_prod, eval_add]
  rw [mul_add]
  have h1 : (∏ k, (Z k).eval u) * (∏ k, (W k).eval u) *
      (((Z i).eval u)⁻¹*((W j).eval u)⁻¹) =
      ((∏ k, (Z k).eval u)*((Z i).eval u)⁻¹) *
      ((∏ k, (W k).eval u)*((W j).eval u)⁻¹) := by ring
  have h2 : (∏ k, (Z k).eval u) * (∏ k, (W k).eval u) *
      (((W i).eval u)⁻¹*((Z j).eval u)⁻¹) =
      ((∏ k, (W k).eval u)*((W i).eval u)⁻¹) *
      ((∏ k, (Z k).eval u)*((Z j).eval u)⁻¹) := by ring
  rw [h1,h2,product_mul_inverse _ i (hZ i),product_mul_inverse _ j (hW j),
    product_mul_inverse _ i (hW i),product_mul_inverse _ j (hZ j)]
  simp only [exceptProduct, eval_prod]

theorem product_degree_bound {r : ℕ} (Z : Fin r → ℂ[X]) (d : ℕ)
    (hZ : ∀ i, (Z i).natDegree ≤ d) : (∏ i, Z i).natDegree ≤ r*d := by
  calc
    _ ≤ ∑ i, (Z i).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _i : Fin r, d := Finset.sum_le_sum (fun i _ => hZ i)
    _ = r*d := by simp

theorem exceptProduct_degree_bound {r : ℕ} (Z : Fin r → ℂ[X]) (d : ℕ)
    (hZ : ∀ i, (Z i).natDegree ≤ d) (i : Fin r) :
    (exceptProduct Z i).natDegree ≤ r*d := by
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, (Z j).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ j, (Z j).natDegree := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    _ ≤ r*d := by
      calc
        _ ≤ ∑ _j : Fin r, d := Finset.sum_le_sum (fun j _ => hZ j)
        _ = _ := by simp

theorem denominator_degree_bound {r : ℕ} (Z W : Fin r → ℂ[X]) (d : ℕ)
    (hZ : ∀ i, (Z i).natDegree ≤ d) (hW : ∀ i, (W i).natDegree ≤ d) :
    (denominator Z W).natDegree ≤ 2*r*d := by
  have h := natDegree_mul_le_of_le (product_degree_bound Z d hZ) (product_degree_bound W d hW)
  dsimp [denominator]
  exact h.trans_eq (by ring)

theorem crossNumerator_degree_bound {r : ℕ} (Z W : Fin r → ℂ[X]) (d : ℕ)
    (hZ : ∀ i, (Z i).natDegree ≤ d) (hW : ∀ i, (W i).natDegree ≤ d) (i j : Fin r) :
    (crossNumerator Z W i j).natDegree ≤ 2*r*d := by
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_mul_le_of_le (exceptProduct_degree_bound Z d hZ i)
      (exceptProduct_degree_bound W d hW j)).trans_eq (by ring)
  · exact (natDegree_mul_le_of_le (exceptProduct_degree_bound W d hW i)
      (exceptProduct_degree_bound Z d hZ j)).trans_eq (by ring)

def numeratorMatrix {r : ℕ} (Z W : Fin r → ℂ[X]) (ρ : StateMatrix r)
    (x y : StateConfiguration (r+1)) : ℂ[X] :=
  let X := (RetainedGrowth.configurationSuccEquiv r).symm x
  let Y := (RetainedGrowth.configurationSuccEquiv r).symm y
  ∑ i, ∑ j, crossNumerator Z W i j *
    C ((localAdjoint i X.2 * ρ * localAdjoint j Y.2) X.1 Y.1)

theorem retainedCross_cleared {r : ℕ} (Z W : Fin r → ℂ[X]) (ρ : StateMatrix r)
    (u : ℂ) (hZ : ∀ i, (Z i).eval u ≠ 0) (hW : ∀ i, (W i).eval u ≠ 0)
    (x y : StateConfiguration (r+1)) :
    (denominator Z W).eval u *
      retainedCross (fun i => ((Z i).eval u)⁻¹) (fun i => ((W i).eval u)⁻¹) ρ x y =
        (numeratorMatrix Z W ρ x y).eval u := by
  simp only [retainedCross, block, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    numeratorMatrix, eval_finsetSum, eval_mul, eval_C, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc, cleared_cross_kernel Z W u hZ hW i j]

theorem numeratorMatrix_degree_bound {r : ℕ} (Z W : Fin r → ℂ[X]) (ρ : StateMatrix r)
    (d : ℕ) (hZ : ∀ i, (Z i).natDegree ≤ d) (hW : ∀ i, (W i).natDegree ≤ d)
    (x y : StateConfiguration (r+1)) :
    (numeratorMatrix Z W ρ x y).natDegree ≤ 2*r*d := by
  unfold numeratorMatrix
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_mul_C_le _ _).trans (crossNumerator_degree_bound Z W d hZ hW i j)

abbrev PolynomialState (r : ℕ) := Matrix (StateConfiguration r) (StateConfiguration r) ℂ[X]

def evalState {r : ℕ} (P : PolynomialState r) (u : ℂ) : StateMatrix r :=
  fun x y => (P x y).eval u

def polynomialSandwich {r : ℕ} (i j : Fin r) (a b : ColorIndex) (P : PolynomialState r)
    (x y : StateConfiguration r) : ℂ[X] :=
  ∑ s, ∑ t, C (localAdjoint i a x s) * P s t * C (localAdjoint j b t y)

theorem polynomialSandwich_eval {r : ℕ} (i j : Fin r) (a b : ColorIndex)
    (P : PolynomialState r) (u : ℂ) (x y : StateConfiguration r) :
    (polynomialSandwich i j a b P x y).eval u =
      (localAdjoint i a * evalState P u * localAdjoint j b) x y := by
  simp only [polynomialSandwich, eval_finsetSum, eval_mul, eval_C, Matrix.mul_apply,
    Finset.sum_mul, evalState]
  exact Finset.sum_comm

def polynomialNumerator {r : ℕ} (Z W : Fin r → ℂ[X]) (P : PolynomialState r) :
    PolynomialState (r+1) := fun x y =>
  let X := (RetainedGrowth.configurationSuccEquiv r).symm x
  let Y := (RetainedGrowth.configurationSuccEquiv r).symm y
  ∑ i, ∑ j, crossNumerator Z W i j * polynomialSandwich i j X.2 Y.2 P X.1 Y.1

theorem polynomialNumerator_eval {r : ℕ} (Z W : Fin r → ℂ[X]) (P : PolynomialState r)
    (u : ℂ) (hZ : ∀ i, (Z i).eval u ≠ 0) (hW : ∀ i, (W i).eval u ≠ 0) :
    evalState (polynomialNumerator Z W P) u =
      (denominator Z W).eval u •
      retainedCross (fun i => ((Z i).eval u)⁻¹) (fun i => ((W i).eval u)⁻¹) (evalState P u) := by
  ext x y
  simp only [evalState, polynomialNumerator, eval_finsetSum, eval_mul,
    polynomialSandwich_eval, retainedCross, block, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc, cleared_cross_kernel Z W u hZ hW i j]

theorem polynomialSandwich_degree {r : ℕ} (i j : Fin r) (a b : ColorIndex)
    (P : PolynomialState r) (e : ℕ) (hP : ∀ x y, (P x y).natDegree ≤ e)
    (x y : StateConfiguration r) : (polynomialSandwich i j a b P x y).natDegree ≤ e := by
  apply natDegree_sum_le_of_forall_le
  intro s _
  apply natDegree_sum_le_of_forall_le
  intro t _
  have h := natDegree_mul_le_of_le
    (natDegree_mul_le_of_le (show (C (localAdjoint i a x s)).natDegree ≤ 0 by simp)
      (hP s t)) (show (C (localAdjoint j b t y)).natDegree ≤ 0 by simp)
  simpa using h

theorem polynomialNumerator_degree {r : ℕ} (Z W : Fin r → ℂ[X]) (P : PolynomialState r)
    (d e : ℕ) (hZ : ∀ i, (Z i).natDegree ≤ d) (hW : ∀ i, (W i).natDegree ≤ d)
    (hP : ∀ x y, (P x y).natDegree ≤ e) (x y : StateConfiguration (r+1)) :
    (polynomialNumerator Z W P x y).natDegree ≤ 2*r*d+e := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact natDegree_mul_le_of_le (crossNumerator_degree_bound Z W d hZ hW i j)
    (polynomialSandwich_degree i j _ _ P e hP _ _)

#print axioms cleared_cross_kernel
#print axioms denominator_degree_bound
#print axioms crossNumerator_degree_bound
#print axioms retainedCross_cleared
#print axioms numeratorMatrix_degree_bound
#print axioms polynomialNumerator_eval
#print axioms polynomialNumerator_degree
end Color.CurrentDenominator
