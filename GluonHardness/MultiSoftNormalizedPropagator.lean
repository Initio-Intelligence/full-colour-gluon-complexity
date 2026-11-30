import GluonHardness.MultiSoftFactorControl

/-! The controlled rational factor is the literal monomial-normalized propagator. -/
noncomputable section
namespace Color.MultiSoftNormalizedPropagator
open FourGluonSeed Polynomial MultiSoftPolynomial MultiSoftRecoil

theorem normalized_inverse {m : ℕ} (q : Fin m → R4) (S : Finset (Fin 4 ⊕ Fin m))
    (U : ℝ[X]) (d : ℕ) (h : channelNumerator q S=Polynomial.X^d*U)
    (t : ℝ) (ht : t ≠ 0) (hR : (recoilPoly q).eval t ≠ 0) (hU : U.eval t ≠ 0) :
    t^d*(dot (∑ i ∈ S, momenta q (diagonalEnergy t) i)
      (∑ i ∈ S, momenta q (diagonalEnergy t) i))⁻¹ =
      ((recoilPoly q).eval t)^2*(U.eval t)⁻¹ := by
  have hdot : dot (totalOutgoing q (diagonalEnergy t)) ell ≠ 0 := by
    intro hz
    apply hR
    rw [recoilPoly_eval,hz,mul_zero]
  have he := channelNumerator_eval q S t hdot
  rw [h,eval_mul,eval_pow,eval_X] at he
  let D := dot (∑ i ∈ S, momenta q (diagonalEnergy t) i)
      (∑ i ∈ S, momenta q (diagonalEnergy t) i)
  have hD : D ≠ 0 := by
    intro hz
    change t^d*U.eval t=(recoilPoly q).eval t^2*D at he
    rw [hz,mul_zero] at he
    exact (mul_ne_zero (pow_ne_zero d ht) hU) he
  change t^d*D⁻¹=(recoilPoly q).eval t^2*(U.eval t)⁻¹
  field_simp
  simpa only [D,mul_comm] using he

#print axioms normalized_inverse
end Color.MultiSoftNormalizedPropagator
