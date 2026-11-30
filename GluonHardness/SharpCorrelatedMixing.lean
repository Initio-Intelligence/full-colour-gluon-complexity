import GluonHardness.TensorChannelResolution
import GluonHardness.MatrixSchattenBounds

noncomputable section
namespace Color.SharpCorrelatedMixing
open Matrix Finset OrthogonalSpectralEnergy MatrixSchattenBounds TensorChannelResolution
open DepolarizationMixing DipoleWordBounds GadgetPowers
open scoped Matrix MatrixOrder ComplexOrder

theorem vector_energy {r : ℕ} (A : StateMatrix r) : energy (vectorize A)=hsSq A := by
  let e := Equiv.arrowProdEquivProdArrow (Fin r) (fun _ => Fin 8) (fun _ => Fin 8)
  rw [energy,←e.symm.sum_comp (fun x => Complex.normSq (vectorize A x)),Fintype.sum_prod_type]
  exact Finset.sum_comm

private theorem proj_entry (r : ℕ) (x y : Configuration r) :
    P (0:Modes r) x y=(tensorLimitKernel r x y:ℂ) := by simp [P,RepeatedPairMoments.Q,tensor,tensorLimitKernel]

private theorem damp_mul_proj (r k : ℕ) :
    weighted P (damped (r:=r) k)*P (0:Modes r)=0 := by
  simp only [weighted,Matrix.sum_mul,smul_mul_assoc,(resolution r).orth,smul_ite,smul_zero,
    Finset.sum_ite_eq',mem_univ,ite_true,damped,ite_eq_left rfl,Complex.ofReal_zero,zero_smul]

private theorem centered {r : ℕ} (x : Configuration r → ℂ) :
    energy (x-tensorLimitAction r x) ≤ energy x := by
  let w : Modes r → ℝ := fun j => if j=0 then 0 else 1
  have he : weighted P w=1-P (0:Modes r) := by
    rw [←(resolution r).complete,weighted,←Finset.add_sum_erase _ _ (mem_univ (0:Modes r)),
      ←Finset.add_sum_erase _ P (mem_univ (0:Modes r))]
    simp only [w,ite_eq_left rfl,ite_true,Complex.ofReal_zero,zero_smul,zero_add,add_sub_cancel_left]
    apply sum_congr rfl
    intro i hi
    rw [ite_eq_right (mem_erase.mp hi).1]; simp
  have hlim : P (0:Modes r) *ᵥ x=tensorLimitAction r x := by
    ext i; simp [Matrix.mulVec,dotProduct,proj_entry,tensorLimitAction]
  have hb := spectral_bound (resolution r) w x 1 (by intro i; unfold w; split <;> norm_num)
  simpa only [he,Matrix.sub_mulVec,Matrix.one_mulVec,hlim,one_pow,one_mul] using hb

theorem centered_contraction (r k : ℕ) (x : Configuration r → ℂ) :
    energy (tensorPowerAction r k x-tensorLimitAction r x) ≤
      ((1/2:ℝ)^k)^2*energy (x-tensorLimitAction r x) := by
  have hlim : P (0:Modes r) *ᵥ x=tensorLimitAction r x := by
    ext i; simp [Matrix.mulVec,dotProduct,proj_entry,tensorLimitAction]
  have hd : weighted P (damped k) *ᵥ x=tensorPowerAction r k x-tensorLimitAction r x := by
    ext i; simp [Matrix.mulVec,dotProduct,damped_kernel,tensorPowerAction,tensorLimitAction,
      sub_mul,Finset.sum_sub_distrib]
  have hb := spectral_bound (resolution r) (damped k) (x-tensorLimitAction r x) _ (eigen_bound k)
  simpa only [←hlim,Matrix.mulVec_sub,Matrix.mulVec_mulVec,damp_mul_proj,Matrix.zero_mulVec,sub_zero,hd] using hb

private theorem vector_sub {r : ℕ} (A B : StateMatrix r) : vectorize (A-B)=vectorize A-vectorize B := rfl
private theorem vector_limit {r : ℕ} (A : StateMatrix r) :
    vectorize (tensorLimitOnMatrix r A)=tensorLimitAction r (vectorize A) := rfl
private theorem vector_power {r : ℕ} (k : ℕ) (A : StateMatrix r) :
    vectorize (tensorPowerOnMatrix r k A)=tensorPowerAction r k (vectorize A) := rfl

theorem density_hs (r k : ℕ) (A : StateMatrix r) (hp : A.PosSemidef) (ht : A.trace=1) :
    hsNorm (tensorPowerOnMatrix r k A-maximallyMixed r) ≤
      (1/2:ℝ)^k*hsNorm (A-maximallyMixed r) ∧ hsNorm (A-maximallyMixed r)≤1 := by
  have he : tensorLimitOnMatrix r A=maximallyMixed r := by
    rw [tensorLimitOnMatrix_eq_depolarized,ht]; rfl
  have hb := centered_contraction r k (vectorize A)
  have hcent := centered (vectorize A)
  rw [←vector_power,←vector_limit,←vector_sub,←vector_sub,vector_energy,vector_energy,he] at hb
  rw [←vector_limit,←vector_sub,vector_energy,vector_energy,he] at hcent
  constructor
  · unfold hsNorm
    rw [←Real.sqrt_sq (show 0≤(1/2:ℝ)^k by positivity),←Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hb
  · apply Real.sqrt_le_one.mpr
    exact hcent.trans (density_energy A hp ht)

theorem density_trace (r k : ℕ) (A : StateMatrix r) (hp : A.PosSemidef) (ht : A.trace=1) :
    traceNorm (tensorPowerOnMatrix r k A-maximallyMixed r) ≤ Real.sqrt ((8:ℝ)^r)*(1/2:ℝ)^k := by
  have h := density_hs r k A hp ht
  have hb := trace_le_hs (tensorPowerOnMatrix r k A-maximallyMixed r)
  simp [StateConfiguration] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (h.1.trans (mul_le_of_le_one_right (by positivity) h.2)) (by positivity))


theorem written_trace_bound (r k : ℕ) (A : StateMatrix r) (hp : A.PosSemidef) (ht : A.trace=1) :
    traceNorm (tensorPowerOnMatrix r k A-maximallyMixed r) ≤ (8:ℝ)^((r:ℝ)/2)*(1/2:ℝ)^k := by
  have he : Real.sqrt ((8:ℝ)^r)=(8:ℝ)^((r:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast (8:ℝ) r,←Real.rpow_mul (by norm_num)]
    congr 1; ring
  simpa only [he] using density_trace r k A hp ht

theorem single_site (k : ℕ) (x : PairIndex → ℂ) :
    Real.sqrt (energy (((Complex.ofRealHom.mapMatrix (Depolarization.phiMatrix^k))-
      RepeatedPairMoments.Q 0) *ᵥ x)) ≤ (1/2:ℝ)^k*Real.sqrt (energy x) := by
  let e : PairIndex ≃ Configuration 1 := (Equiv.funUnique (Fin 1) PairIndex).symm
  let v : Configuration 1 → ℂ := fun i => x (i 0)
  have he : energy v=energy x := by
    unfold energy
    exact (e.sum_comp (fun i => Complex.normSq (v i))).symm
  have hv (i : PairIndex) : ((tensorPowerAction 1 k v-tensorLimitAction 1 v) (e i)) =
      (((Complex.ofRealHom.mapMatrix (Depolarization.phiMatrix^k))-RepeatedPairMoments.Q 0) *ᵥ x) i := by
    simp only [Pi.sub_apply,tensorPowerAction,tensorLimitAction]
    rw [←e.sum_comp,←e.sum_comp,←Finset.sum_sub_distrib]
    unfold Matrix.mulVec dotProduct
    apply sum_congr rfl
    intro j _
    simp [e,v,tensorPowerKernel,tensorLimitKernel,Matrix.sub_apply,RepeatedPairMoments.Q,sub_mul]
  have h := action_bound 1 k v
  rw [he] at h
  unfold energy at h
  rw [←e.sum_comp,show (fun i => Complex.normSq ((tensorPowerAction 1 k v-tensorLimitAction 1 v) (e i))) =
    (fun i => Complex.normSq ((((Complex.ofRealHom.mapMatrix (Depolarization.phiMatrix^k))-RepeatedPairMoments.Q 0) *ᵥ x) i)) from
    funext (fun i => congrArg Complex.normSq (hv i))] at h
  rw [←Real.sqrt_sq (show 0≤(1/2:ℝ)^k by positivity),←Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt h

end Color.SharpCorrelatedMixing
