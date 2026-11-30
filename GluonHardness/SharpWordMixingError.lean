import GluonHardness.SharpDipoleNorm
import GluonHardness.SharpCorrelatedMixing

noncomputable section
namespace Color.SharpWordMixingError
open Matrix Finset MatrixSchattenBounds OrthogonalSpectralEnergy DipoleWordBounds DepolarizationMixing
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem hs_le_op (A : Mat I) : hsNorm A ≤ Real.sqrt (Fintype.card I)*‖A‖ := by
  have hc (j : I) : (∑ i,Complex.normSq (A i j)) ≤ ‖A‖^2 := by
    let e : EuclideanSpace ℂ I := WithLp.toLp 2 (Pi.single j 1)
    have h := l2_opNorm_mulVec A e
    have he : ‖e‖=1 := by simp [e]
    rw [he,mul_one] at h
    have hs := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
    rw [EuclideanSpace.norm_sq_eq] at hs
    simpa [e,Matrix.mulVec_single,Complex.sq_norm] using hs
  have hb : hsSq A ≤ (Fintype.card I:ℝ)*‖A‖^2 := by
    simpa [hsSq] using sum_le_sum (s:=univ) (fun j _ => hc j)
  unfold hsNorm
  rw [←Real.sqrt_sq (norm_nonneg A),←Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt hb

theorem trace_hs_bound (A B : Mat I) : ‖(A*B).trace‖≤hsNorm A*hsNorm B := by
  let a : I×I → ℝ := fun p => ‖A p.1 p.2‖
  let b : I×I → ℝ := fun p => ‖B p.2 p.1‖
  have h₁ : ∑ p,a p^2=hsSq A := by
    rw [Fintype.sum_prod_type,sum_comm]; simp [a,hsSq,Complex.sq_norm]
  have h₂ : ∑ p,b p^2=hsSq B := by simp [Fintype.sum_prod_type,b,hsSq,Complex.sq_norm]
  have ht : (A*B).trace=∑ p : I×I,A p.1 p.2*B p.2 p.1 := by
    rw [Fintype.sum_prod_type]; rfl
  rw [ht]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  change (∑ p,a p*b p)≤_
  have hs := sum_mul_sq_le_sq_mul_sq univ a b
  rw [h₁,h₂] at hs
  apply le_of_sq_le_sq _ (by unfold hsNorm; positivity)
  simpa only [hsNorm,mul_pow,Real.sq_sqrt (hsSq_nonneg _)] using hs

theorem error_bound (r k : ℕ) (A : StateMatrix r) (hp : A.PosSemidef) (ht : A.trace=1)
    (w : List (Fin r×Fin r)) :
    ‖(tensorPowerOnMatrix r k A*wordObservable w).trace -
        (maximallyMixed r*wordObservable w).trace‖ ≤
      6^w.length * Real.sqrt ((8:ℝ)^r) * (1/2:ℝ)^k := by
  rw [←Matrix.trace_sub,←sub_mul]
  have h := SharpCorrelatedMixing.density_hs r k A hp ht
  have he := h.1.trans (mul_le_of_le_one_right (by positivity) h.2)
  have ho := hs_le_op (wordObservable w)
  simp [StateConfiguration] at ho
  have hw := ho.trans (mul_le_mul_of_nonneg_left (SharpDipoleNorm.word_norm w) (Real.sqrt_nonneg _))
  exact (trace_hs_bound ..).trans ((mul_le_mul he hw (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring))

theorem cutoff (r m L k : ℕ) (hk : L+3*m+2*r+3≤k) :
    (6:ℝ)^m*Real.sqrt ((8:ℝ)^r)*(1/2:ℝ)^k < (1/2:ℝ)^(L+2) := by
  have hm : (6:ℝ)^m≤(2:ℝ)^(3*m) := by rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hr : Real.sqrt ((8:ℝ)^r)≤(2:ℝ)^(2*r) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [pow_mul,←pow_mul, mul_comm r, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hp := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num) hk
  calc
    _ ≤ (2:ℝ)^(3*m)*2^(2*r)*(1/2:ℝ)^(L+3*m+2*r+3) :=
      mul_le_mul (mul_le_mul hm hr (Real.sqrt_nonneg _) (by positivity)) hp (by positivity) (by positivity)
    _ = (1/2:ℝ)^L / 8 := by
      simp only [one_div,inv_pow,pow_add]
      field_simp
      norm_num
    _ < _ := by rw [pow_add]; have := pow_pos (by norm_num : (0:ℝ)<1/2) L; norm_num; linarith

theorem normalized_word_cutoff {r k L : ℕ} (A : StateMatrix r) (hp : A.PosSemidef)
    (ht : A.trace=1) (w : List (Fin r×Fin r)) (hk : L+3*w.length+2*r+3≤k) :
    ‖(tensorPowerOnMatrix r k A*wordObservable w).trace -
      (wordObservable w).trace / (8:ℂ)^r‖ < (1/2:ℝ)^(L+2) := by
  rw [←maximallyMixed_pairing]
  exact (error_bound r k A hp ht w).trans_lt (cutoff r w.length L k hk)

end Color.SharpWordMixingError
