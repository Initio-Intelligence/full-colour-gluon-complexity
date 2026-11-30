import GluonHardness.FundamentalGenerators
import GluonHardness.RealBridge
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Field

namespace Color.FundamentalGenerators

noncomputable def interpretEntry (x : Entry) : ℂ :=
  (interpret x.1 : ℂ) + (interpret x.2 : ℂ) * Complex.I

theorem interpretEntry_add (x y : Entry) :
    interpretEntry (add x y) = interpretEntry x + interpretEntry y := by
  simp only [interpretEntry, add, interpret_add, Complex.ofReal_add]
  ring

theorem interpretEntry_neg (x : Entry) : interpretEntry (neg x) = -interpretEntry x := by
  simp only [interpretEntry, neg, interpret_neg, Complex.ofReal_neg]
  ring

theorem interpretEntry_mul (x y : Entry) :
    interpretEntry (mul x y) = interpretEntry x * interpretEntry y := by
  apply Complex.ext <;>
    simp [interpretEntry, mul, interpret_add, interpret_neg, interpret_mul,
      Complex.mul_re, Complex.mul_im, sub_eq_add_neg]

theorem interpretEntry_imag (x : ZRoot3) :
    interpretEntry (imagEntry x) = (interpret x : ℂ) * Complex.I := by
  simp [interpretEntry, imagEntry, interpret_zero]

theorem interpretEntry_sum3 (f : Fin 3 → Entry) :
    interpretEntry (sum3 f) = ∑ i : Fin 3, interpretEntry (f i) := by
  simp only [sum3, interpretEntry_add, Fin.sum_univ_three]
  ring

theorem interpretEntry_sum8 (f : Fin 8 → Entry) :
    interpretEntry (sum8 f) = ∑ i : Fin 8, interpretEntry (f i) := by
  simp [sum8, interpretEntry_add, Fin.sum_univ_succ]

noncomputable def scaledMatrix (a : Fin 8) (i j : Fin 3) : ℂ :=
  interpretEntry (generator a i j)

/-- Transport of the exhaustive exact commutator to ordinary complex arithmetic. -/
theorem complex_scaled_commutator (a b : Fin 8) (i j : Fin 3) :
    (∑ k : Fin 3, scaledMatrix a i k * scaledMatrix b k j) -
      (∑ k : Fin 3, scaledMatrix b i k * scaledMatrix a k j) =
    3 * Complex.I * ∑ c : Fin 8, (interpret (G a b c) : ℂ) * scaledMatrix c i j := by
  have h := congrArg interpretEntry (scaled_commutator a b i j)
  simp only [interpretEntry_add, interpretEntry_neg, matrixMul,
    interpretEntry_sum3, interpretEntry_mul, interpretEntry_sum8,
    interpretEntry_imag, interpret_scale, Complex.ofReal_mul] at h
  norm_num at h
  simp only [scaledMatrix, sub_eq_add_neg]
  rw [h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- Standard normalization T=lambda/2 obtained from the scaled explicit matrices. -/
noncomputable def fundamentalMatrix (a : Fin 8) (i j : Fin 3) : ℂ :=
  scaledMatrix a i j / 6

/-- With f=G/2 the explicit fundamental generators obey [T_a,T_b]=i f_abc T_c. -/
theorem fundamental_commutator (a b : Fin 8) (i j : Fin 3) :
    (∑ k : Fin 3, fundamentalMatrix a i k * fundamentalMatrix b k j) -
      (∑ k : Fin 3, fundamentalMatrix b i k * fundamentalMatrix a k j) =
    Complex.I * ∑ c : Fin 8, ((interpret (G a b c) : ℂ) / 2) *
      fundamentalMatrix c i j := by
  have h := complex_scaled_commutator a b i j
  unfold fundamentalMatrix
  simp only [div_mul_div_comm, ← Finset.sum_div]
  rw [← sub_div, h]
  ring

#print axioms complex_scaled_commutator
#print axioms fundamental_commutator

theorem fundamental_traceless (a : Fin 8) :
    (∑ i : Fin 3, fundamentalMatrix a i i) = 0 := by
  have h := congrArg interpretEntry (scaled_traceless a)
  rw [interpretEntry_sum3] at h
  have hz : interpretEntry zero = 0 := by
    simp [zero, realEntry, interpretEntry, interpret_zero]
  rw [hz] at h
  simp only [fundamentalMatrix, scaledMatrix, ← Finset.sum_div, h, zero_div]

theorem fundamental_trace_pair (a b : Fin 8) :
    (∑ i : Fin 3, ∑ k : Fin 3,
      fundamentalMatrix a i k * fundamentalMatrix b k i) =
    if a = b then (1/2 : ℂ) else 0 := by
  have h := congrArg interpretEntry (scaled_trace_pair a b)
  simp only [interpretEntry_sum3, matrixMul, interpretEntry_mul] at h
  unfold fundamentalMatrix scaledMatrix
  simp only [div_mul_div_comm, ← Finset.sum_div]
  rw [h]
  split <;> simp_all [interpretEntry, realEntry, interpret, ZRoot3.zero]
  norm_num

#print axioms fundamental_traceless
#print axioms fundamental_trace_pair

theorem interpretEntry_conjugate (x : Entry) :
    interpretEntry (conjugate x) = star (interpretEntry x) := by
  apply Complex.ext <;>
    simp [interpretEntry, conjugate, interpret_neg]

theorem fundamental_hermitian (a : Fin 8) (i j : Fin 3) :
    star (fundamentalMatrix a j i) = fundamentalMatrix a i j := by
  have h := congrArg interpretEntry (scaled_hermitian a i j)
  rw [interpretEntry_conjugate] at h
  simp only [fundamentalMatrix, scaledMatrix, star_div₀, h, star_ofNat]

#print axioms fundamental_hermitian
end Color.FundamentalGenerators
