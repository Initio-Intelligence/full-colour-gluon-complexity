import GluonHardness.ColorJacobi
import GluonHardness.ColorTensorInvariance
import GluonHardness.FourGluonSeed
import GluonHardness.InclusiveCurrent

/-! Actual adjoint commutators and color conservation. -/
noncomputable section
namespace Color.ColorConservation
open AdjointColor DipoleWordBounds DepolarizationMixing FourGluonSeed SplittingChannel
open scoped Matrix MatrixOrder ComplexOrder

abbrev fC (a b c : ColorIndex) : ℂ := (structureConstant a b c : ℂ)

theorem complex_G_commutator (a b i j : ColorIndex) :
    (∑ k : ColorIndex, (interpret (G a i k) : ℂ) * interpret (G b k j)) -
      (∑ k : ColorIndex, (interpret (G b i k) : ℂ) * interpret (G a k j)) =
      -(∑ k : ColorIndex, (interpret (G a b k) : ℂ) * interpret (G k i j)) := by
  have hr := congrArg interpret (ColorJacobi.commutator_G a b i j)
  simp only [interpret_sum8_finset, interpret_add, interpret_mul, interpret_neg,
    Finset.sum_add_distrib, Finset.sum_neg_distrib] at hr
  have hc := congrArg Complex.ofReal hr
  simpa only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_sum,
    Complex.ofReal_mul, sub_eq_add_neg] using hc

theorem adjoint_mul_entry (a b i j k : ColorIndex) :
    adjointMatrix a i k * adjointMatrix b k j =
      -((interpret (G a i k) : ℂ) * interpret (G b k j)) / 4 := by
  rw [adjointMatrix_eq, adjointMatrix_eq]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem adjoint_structure_entry (a b c i j : ColorIndex) :
    Complex.I * (fC a b c * adjointMatrix c i j) =
      ((interpret (G a b c) : ℂ) * interpret (G c i j)) / 4 := by
  simp only [fC, structureConstant, Complex.ofReal_div, Complex.ofReal_ofNat, adjointMatrix_eq]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Actual conventionally normalized adjoint matrices satisfy the SU(3) commutator. -/
theorem adjoint_commutator_entry (a b i j : ColorIndex) :
    (∑ k, adjointMatrix a i k * adjointMatrix b k j) -
      (∑ k, adjointMatrix b i k * adjointMatrix a k j) =
      Complex.I * ∑ c, fC a b c * adjointMatrix c i j := by
  rw [Finset.mul_sum]
  simp only [adjoint_mul_entry, adjoint_structure_entry, ← Finset.sum_div,
    Finset.sum_neg_distrib]
  have h := complex_G_commutator a b i j
  linear_combination -(1/4 : ℂ) * h

theorem adjoint_commutator (a b : ColorIndex) :
    adjointMatrix a * adjointMatrix b - adjointMatrix b * adjointMatrix a =
      Complex.I • ∑ c : ColorIndex, fC a b c • adjointMatrix c := by
  ext i j
  simpa only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul] using adjoint_commutator_entry a b i j

/-- The actual local matrix action replaces just one color coordinate. -/
theorem localAdjoint_action {r : ℕ} (i : Fin r) (a : ColorIndex)
    (ψ : StateConfiguration r → ℂ) (x : StateConfiguration r) :
    (localAdjoint i a *ᵥ ψ) x =
      ∑ b : ColorIndex, adjointMatrix a (x i) b * ψ (Function.update x i b) := by
  classical
  symm
  apply Fintype.sum_of_injective (fun b => Function.update x i b)
  · intro b c h
    simpa using congrFun h i
  · intro y hy
    have hn : ¬ ∀ s : Fin r, s ≠ i → x s = y s := by
      intro h
      apply hy
      refine ⟨y i,?_⟩
      funext s
      by_cases hs : s = i
      · subst s; simp
      · simpa [Function.update_of_ne hs] using h s hs
    simp [localAdjoint, hn]
  · intro b
    have hx : ∀ s : Fin r, s ≠ i → x s = Function.update x i b s := by
      intro s hs
      simp [Function.update_of_ne hs]
    simp only [localAdjoint, if_pos hx, Function.update_self]

def totalCharge (r : ℕ) (a : ColorIndex) : StateMatrix r := ∑ i : Fin r, localAdjoint i a

def IsSinglet {r : ℕ} (ψ : StateConfiguration r → ℂ) : Prop :=
  ∀ a : ColorIndex, totalCharge r a *ᵥ ψ = 0

theorem totalCharge_action {r : ℕ} (a : ColorIndex) (ψ : StateConfiguration r → ℂ)
    (x : StateConfiguration r) :
    (totalCharge r a *ᵥ ψ) x = ∑ i : Fin r, ∑ b : ColorIndex,
      adjointMatrix a (x i) b * ψ (Function.update x i b) := by
  simp only [totalCharge, Matrix.sum_mulVec, Finset.sum_apply, localAdjoint_action]

theorem totalCharge_hermitian (r : ℕ) (a : ColorIndex) :
    (totalCharge r a).conjTranspose = totalCharge r a := by
  simp only [totalCharge, Matrix.conjTranspose_sum, LocalChannelPass.localAdjoint_hermitian]

theorem localAdjoint_commute_of_ne {r : ℕ} (i j : Fin r) (a b : ColorIndex) (h : i ≠ j) :
    localAdjoint i a * localAdjoint j b = localAdjoint j b * localAdjoint i a := by
  classical
  simp only [← ThreeLayerTrace.tensorProduct_localAdjoint, ThreeLayerTrace.tensorProduct_mul]
  apply congrArg ThreeLayerTrace.tensorProduct
  funext s
  by_cases hi : s = i
  · subst s
    simp [ThreeLayerTrace.localFactors, h]
  · by_cases hj : s = j
    · subst s
      simp [ThreeLayerTrace.localFactors, hi]
    · simp [ThreeLayerTrace.localFactors, hi, hj]

theorem siteEmbedding_sub {r : ℕ} (i : Fin r) (A B : ThreeLayerTrace.LocalMatrix) :
    siteEmbedding i (A-B) = siteEmbedding i A - siteEmbedding i B := by
  classical
  ext x y
  simp only [siteEmbedding, Matrix.sub_apply]
  split <;> simp_all

theorem localAdjoint_commutator {r : ℕ} (i : Fin r) (a b : ColorIndex) :
    localAdjoint i a * localAdjoint i b - localAdjoint i b * localAdjoint i a =
      Complex.I • ∑ c : ColorIndex, fC a b c • localAdjoint i c := by
  simp_rw [← siteEmbedding_adjoint, ← siteEmbedding_mul]
  rw [← siteEmbedding_sub, adjoint_commutator, siteEmbedding_smul, siteEmbedding_sum]
  simp_rw [siteEmbedding_smul]

theorem totalCharge_local_commutator {r : ℕ} (i : Fin r) (a b : ColorIndex) :
    totalCharge r a * localAdjoint i b - localAdjoint i b * totalCharge r a =
      Complex.I • ∑ c : ColorIndex, fC a b c • localAdjoint i c := by
  classical
  unfold totalCharge
  rw [Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · exact localAdjoint_commutator i a b
  · intro j hj hji
    exact sub_eq_zero.mpr (localAdjoint_commute_of_ne j i a b hji)
  · simp

theorem adjointMatrix_eq_f (a b c : ColorIndex) :
    adjointMatrix a b c = -Complex.I * fC a b c := by
  simp only [adjointMatrix_eq, fC, structureConstant, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

/-- Retain the emitted color index, with arbitrary complex emitter weights. -/
def emittedVector {r : ℕ} (w : Fin r → ℂ) (ψ : StateConfiguration r → ℂ) :
    StateConfiguration r × ColorIndex → ℂ :=
  fun q => ∑ i : Fin r, w i * (localAdjoint i q.2 *ᵥ ψ) q.1

theorem emitted_slice {r : ℕ} (w : Fin r → ℂ) (ψ : StateConfiguration r → ℂ) (a : ColorIndex) :
    (fun x => emittedVector w ψ (x,a)) = ∑ i : Fin r, w i • (localAdjoint i a *ᵥ ψ) := by
  funext x
  simp only [emittedVector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Old-site charge and the actual new adjoint-leg charge cancel. -/
theorem emitted_charge_cancels {r : ℕ} (w : Fin r → ℂ) (ψ : StateConfiguration r → ℂ)
    (hψ : IsSinglet ψ) (b a : ColorIndex) (x : StateConfiguration r) :
    (totalCharge r b *ᵥ (fun y => emittedVector w ψ (y,a))) x +
      (∑ c : ColorIndex, adjointMatrix b a c * emittedVector w ψ (x,c)) = 0 := by
  have hh (i : Fin r) : totalCharge r b *ᵥ (localAdjoint i a *ᵥ ψ) =
      Complex.I • ∑ c : ColorIndex, fC b a c • (localAdjoint i c *ᵥ ψ) := by
    have h := congrArg (fun M : StateMatrix r => M *ᵥ ψ) (totalCharge_local_commutator i b a)
    simpa only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hψ b, Matrix.mulVec_zero,
      sub_zero, Matrix.smul_mulVec, Matrix.sum_mulVec] using h
  rw [emitted_slice, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, hh, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    emittedVector, adjointMatrix_eq_f, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro c hc
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i hi
  ring

def reindexRetained {r : ℕ} (J : StateConfiguration r × ColorIndex → ℂ) :
    StateConfiguration (r+1) → ℂ := fun x => J ((RetainedGrowth.configurationSuccEquiv r).symm x)

theorem reindex_update_old {r : ℕ} (x : StateConfiguration r) (a c : ColorIndex) (i : Fin r) :
    (RetainedGrowth.configurationSuccEquiv r).symm
      (Function.update (RetainedGrowth.configurationSuccEquiv r (x,a)) i.castSucc c) =
      (Function.update x i c,a) := by
  apply (RetainedGrowth.configurationSuccEquiv r).symm_apply_eq.mpr
  exact (Fin.snoc_update _ _ _ _).symm

theorem reindex_update_fresh {r : ℕ} (x : StateConfiguration r) (a c : ColorIndex) :
    (RetainedGrowth.configurationSuccEquiv r).symm
      (Function.update (RetainedGrowth.configurationSuccEquiv r (x,a)) (Fin.last r) c) = (x,c) := by
  apply (RetainedGrowth.configurationSuccEquiv r).symm_apply_eq.mpr
  exact Fin.update_snoc_last _ _ _

/-- Explicit reindexing identifies the pair-index charge with the actual (r+1)-site charge. -/
theorem retained_charge_action {r : ℕ} (J : StateConfiguration r × ColorIndex → ℂ)
    (b a : ColorIndex) (x : StateConfiguration r) :
    (totalCharge (r+1) b *ᵥ reindexRetained J) (RetainedGrowth.configurationSuccEquiv r (x,a)) =
      (totalCharge r b *ᵥ (fun y => J (y,a))) x + ∑ c : ColorIndex, adjointMatrix b a c * J (x,c) := by
  rw [totalCharge_action, Fin.sum_univ_castSucc]
  simp only [RetainedGrowth.configurationSuccEquiv_old, RetainedGrowth.configurationSuccEquiv_fresh,
    reindexRetained, reindex_update_old, reindex_update_fresh, totalCharge_action]

/-- Actual retained weighted emission preserves singlet amplitudes, for arbitrary correlated inputs. -/
theorem emittedVector_singlet {r : ℕ} (w : Fin r → ℂ) (ψ : StateConfiguration r → ℂ)
    (hψ : IsSinglet ψ) : IsSinglet (reindexRetained (emittedVector w ψ)) := by
  intro b
  funext y
  obtain ⟨⟨x,a⟩,rfl⟩ := (RetainedGrowth.configurationSuccEquiv r).surjective y
  rw [retained_charge_action]
  exact emitted_charge_cancels w ψ hψ b a x

/-- Weighted retained emission intertwines total color charge on arbitrary amplitudes. -/
theorem emitted_charge_covariant {r : ℕ} (w : Fin r → ℂ) (ψ : StateConfiguration r → ℂ)
    (b a : ColorIndex) (x : StateConfiguration r) :
    (totalCharge r b *ᵥ (fun y => emittedVector w ψ (y,a))) x +
      (∑ c : ColorIndex, adjointMatrix b a c * emittedVector w ψ (x,c)) =
      emittedVector w (totalCharge r b *ᵥ ψ) (x,a) := by
  have hh (i : Fin r) : totalCharge r b *ᵥ (localAdjoint i a *ᵥ ψ) =
      localAdjoint i a *ᵥ (totalCharge r b *ᵥ ψ) +
        Complex.I • ∑ c : ColorIndex, fC b a c • (localAdjoint i c *ᵥ ψ) := by
    have h := congrArg (fun M : StateMatrix r => M *ᵥ ψ) (totalCharge_local_commutator i b a)
    simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
      Matrix.sum_mulVec] at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  rw [emitted_slice, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, hh, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.add_apply, emittedVector, adjointMatrix_eq_f, Finset.mul_sum, mul_add]
  rw [Finset.sum_add_distrib, add_assoc]
  have hc : (∑ i : Fin r, ∑ c : ColorIndex,
      w i * (Complex.I * (fC b a c * (localAdjoint i c *ᵥ ψ) x))) +
      (∑ c : ColorIndex, ∑ i : Fin r,
        -Complex.I * fC b a c * (w i * (localAdjoint i c *ᵥ ψ) x)) = 0 := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro c hc
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i hi
    ring
  rw [hc, add_zero]

theorem reindexed_emitted_covariant {r : ℕ} (w : Fin r → ℂ) (ψ : StateConfiguration r → ℂ)
    (b : ColorIndex) :
    totalCharge (r+1) b *ᵥ reindexRetained (emittedVector w ψ) =
      reindexRetained (emittedVector w (totalCharge r b *ᵥ ψ)) := by
  funext y
  obtain ⟨⟨x,a⟩,rfl⟩ := (RetainedGrowth.configurationSuccEquiv r).surjective y
  rw [retained_charge_action]
  simpa only [reindexRetained, Equiv.symm_apply_apply] using emitted_charge_covariant w ψ b a x

/-- The root current matrix is exactly the emitted-vector map. -/
theorem currentMatrix_action {r : ℕ} (w : Fin r → ℂ) (ψ : StateConfiguration r → ℂ) :
    InclusiveCurrent.currentMatrix w *ᵥ ψ = emittedVector w ψ := by
  funext q
  simp only [InclusiveCurrent.currentMatrix, InclusiveCurrent.currentBlock,
    Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    emittedVector, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro x hx
  ring

/-- Actual total charge on the retained pair index, via the explicit site reindexing. -/
def retainedCharge (r : ℕ) (b : ColorIndex) :
    Matrix (StateConfiguration r × ColorIndex) (StateConfiguration r × ColorIndex) ℂ :=
  (totalCharge (r+1) b).submatrix (RetainedGrowth.configurationSuccEquiv r)
    (RetainedGrowth.configurationSuccEquiv r)

theorem retainedCharge_action {r : ℕ} (J : StateConfiguration r × ColorIndex → ℂ)
    (b : ColorIndex) (q : StateConfiguration r × ColorIndex) :
    (retainedCharge r b *ᵥ J) q =
      (totalCharge (r+1) b *ᵥ reindexRetained J) (RetainedGrowth.configurationSuccEquiv r q) := by
  simp only [retainedCharge, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  simpa only [reindexRetained, Equiv.symm_apply_apply] using
    (RetainedGrowth.configurationSuccEquiv r).sum_comp
    (fun y => totalCharge (r+1) b (RetainedGrowth.configurationSuccEquiv r q) y *
      J ((RetainedGrowth.configurationSuccEquiv r).symm y))

/-- The actual rectangular emission matrix intertwines the old and retained charges. -/
theorem currentMatrix_intertwines {r : ℕ} (w : Fin r → ℂ) (b : ColorIndex) :
    retainedCharge r b * InclusiveCurrent.currentMatrix w =
      InclusiveCurrent.currentMatrix w * totalCharge r b := by
  classical
  ext q x
  have h := congrFun (reindexed_emitted_covariant w (Pi.single x (1 : ℂ)) b)
    (RetainedGrowth.configurationSuccEquiv r q)
  rw [← retainedCharge_action, ← currentMatrix_action,
    Matrix.mulVec_mulVec] at h
  simp only [reindexRetained, Equiv.symm_apply_apply] at h
  rw [← currentMatrix_action, Matrix.mulVec_mulVec] at h
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using h

theorem retainedCharge_hermitian (r : ℕ) (b : ColorIndex) :
    (retainedCharge r b).conjTranspose = retainedCharge r b := by
  simp only [retainedCharge, Matrix.conjTranspose_submatrix, totalCharge_hermitian]

/-- Actual weighted-current density emission preserves left color conservation. -/
theorem charge_currentDensity {r : ℕ} (w : Fin r → ℂ) (ρ : StateMatrix r) (b : ColorIndex)
    (hρ : totalCharge r b * ρ = 0) :
    retainedCharge r b * InclusiveCurrent.currentDensity w ρ = 0 := by
  rw [InclusiveCurrent.currentDensity, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    currentMatrix_intertwines,
    Matrix.mul_assoc (InclusiveCurrent.currentMatrix w) (totalCharge r b) ρ,
    hρ, Matrix.mul_zero, Matrix.zero_mul]

/-- Actual weighted-current density emission preserves right color conservation. -/
theorem currentDensity_charge {r : ℕ} (w : Fin r → ℂ) (ρ : StateMatrix r) (b : ColorIndex)
    (hρ : ρ * totalCharge r b = 0) :
    InclusiveCurrent.currentDensity w ρ * retainedCharge r b = 0 := by
  have h := congrArg Matrix.conjTranspose (currentMatrix_intertwines w b)
  simp only [Matrix.conjTranspose_mul, totalCharge_hermitian, retainedCharge_hermitian] at h
  rw [InclusiveCurrent.currentDensity, Matrix.mul_assoc, h, ← Matrix.mul_assoc,
    Matrix.mul_assoc (InclusiveCurrent.currentMatrix w) ρ (totalCharge r b),
    hρ, Matrix.mul_zero, Matrix.zero_mul]

theorem inclusiveDensity_color_conservation {r : ℕ} (u v : Fin r → ℂ) (ρ : StateMatrix r)
    (b : ColorIndex) (hL : totalCharge r b * ρ = 0) (hR : ρ * totalCharge r b = 0) :
    retainedCharge r b * InclusiveCurrent.inclusiveDensity u v ρ = 0 ∧
      InclusiveCurrent.inclusiveDensity u v ρ * retainedCharge r b = 0 := by
  simp only [InclusiveCurrent.inclusiveDensity, Matrix.mul_add, Matrix.add_mul,
    charge_currentDensity u ρ b hL, charge_currentDensity v ρ b hL,
    currentDensity_charge u ρ b hR, currentDensity_charge v ρ b hR, zero_add]
  exact ⟨trivial,trivial⟩

def reindexDensity {r : ℕ}
    (R : Matrix (StateConfiguration r × ColorIndex) (StateConfiguration r × ColorIndex) ℂ) :
    StateMatrix (r+1) := R.submatrix (RetainedGrowth.configurationSuccEquiv r).symm
      (RetainedGrowth.configurationSuccEquiv r).symm

theorem reindexDensity_mul {r : ℕ}
    (M N : Matrix (StateConfiguration r × ColorIndex) (StateConfiguration r × ColorIndex) ℂ) :
    reindexDensity (M*N) = reindexDensity M * reindexDensity N := by
  ext x y
  simp only [reindexDensity, Matrix.submatrix_apply, Matrix.mul_apply]
  exact ((RetainedGrowth.configurationSuccEquiv r).symm.sum_comp
    (fun z => M ((RetainedGrowth.configurationSuccEquiv r).symm x) z *
      N z ((RetainedGrowth.configurationSuccEquiv r).symm y))).symm

theorem reindexDensity_charge (r : ℕ) (b : ColorIndex) :
    reindexDensity (retainedCharge r b) = totalCharge (r+1) b := by
  ext x y
  simp only [reindexDensity, retainedCharge, Matrix.submatrix_apply, Equiv.apply_symm_apply]

theorem reindexDensity_zero (r : ℕ) :
    reindexDensity (0 : Matrix (StateConfiguration r × ColorIndex) (StateConfiguration r × ColorIndex) ℂ) = 0 := rfl

theorem reindexDensity_color_conservation {r : ℕ}
    (R : Matrix (StateConfiguration r × ColorIndex) (StateConfiguration r × ColorIndex) ℂ)
    (b : ColorIndex) (hL : retainedCharge r b * R = 0) (hR : R * retainedCharge r b = 0) :
    totalCharge (r+1) b * reindexDensity R = 0 ∧ reindexDensity R * totalCharge (r+1) b = 0 := by
  constructor
  · have h := congrArg reindexDensity hL
    simpa only [reindexDensity_mul, reindexDensity_charge, reindexDensity_zero] using h
  · have h := congrArg reindexDensity hR
    simpa only [reindexDensity_mul, reindexDensity_charge, reindexDensity_zero] using h

/-- Inclusive emission retains both exact color-conservation equations in the new site space. -/
theorem inclusiveDensity_reindexed_color_conservation {r : ℕ} (u v : Fin r → ℂ)
    (ρ : StateMatrix r) (b : ColorIndex) (hL : totalCharge r b * ρ = 0) (hR : ρ * totalCharge r b = 0) :
    totalCharge (r+1) b * reindexDensity (InclusiveCurrent.inclusiveDensity u v ρ) = 0 ∧
      reindexDensity (InclusiveCurrent.inclusiveDensity u v ρ) * totalCharge (r+1) b = 0 := by
  obtain ⟨hl,hr⟩ := inclusiveDensity_color_conservation u v ρ b hL hR
  exact reindexDensity_color_conservation _ b hl hr

/-- The proved normalized same-parent splitting is a particular actual weighted current. -/
theorem currentMatrix_single_split {r : ℕ} (i : Fin r) :
    InclusiveCurrent.currentMatrix (Pi.single i sqrtThree⁻¹) = splittingMatrix i := by
  classical
  ext q y
  simp [InclusiveCurrent.currentMatrix, InclusiveCurrent.currentBlock, Pi.single_apply,
    splittingMatrix, div_eq_mul_inv, mul_comm]

theorem retainSplit_color_conservation {r : ℕ} (i : Fin r) (ρ : StateMatrix r)
    (b : ColorIndex) (hL : totalCharge r b * ρ = 0) (hR : ρ * totalCharge r b = 0) :
    totalCharge (r+1) b * RetainedGrowth.retainSplit i ρ = 0 ∧
      RetainedGrowth.retainSplit i ρ * totalCharge (r+1) b = 0 := by
  have he : InclusiveCurrent.currentDensity (Pi.single i sqrtThree⁻¹) ρ = splittingDensity i ρ := by
    rw [InclusiveCurrent.currentDensity, currentMatrix_single_split]
    rfl
  have hl := charge_currentDensity (Pi.single i sqrtThree⁻¹) ρ b hL
  have hr := currentDensity_charge (Pi.single i sqrtThree⁻¹) ρ b hR
  rw [he] at hl hr
  exact reindexDensity_color_conservation (splittingDensity i ρ) b hl hr

theorem grow_color_conservation {r : ℕ} (hr : 0 < r) (ρ : StateMatrix r)
    (hρ : ∀ b, totalCharge r b * ρ = 0 ∧ ρ * totalCharge r b = 0) (n : ℕ) :
    ∀ b, totalCharge (r+n) b * RetainedGrowth.grow hr ρ n = 0 ∧
      RetainedGrowth.grow hr ρ n * totalCharge (r+n) b = 0 := by
  induction n with
  | zero => exact hρ
  | succ n ih =>
    intro b
    exact retainSplit_color_conservation _ _ b (ih b).1 (ih b).2

def pairColor (i j k l : ColorIndex) : ℂ := ∑ c : ColorIndex, fC i j c * fC k l c

theorem pairColor_eq (i j k l : ColorIndex) :
    pairColor i j k l = ColorTensorInvariance.pairG i j k l / 4 := by
  simp only [pairColor, fC, structureConstant, Complex.ofReal_div, Complex.ofReal_ofNat,
    div_mul_div_comm]
  norm_num only [show (2 : ℂ)*2 = 4 by norm_num]
  rw [← Finset.sum_div]
  rfl

theorem pairColor_invariant (a i j k l : ColorIndex) :
    (∑ b : ColorIndex, (adjointMatrix a i b * pairColor b j k l +
      adjointMatrix a j b * pairColor i b k l + adjointMatrix a k b * pairColor i j b l +
      adjointMatrix a l b * pairColor i j k b)) = 0 := by
  calc
    _ = (-Complex.I / 8) * (∑ b : ColorIndex,
        (ColorTensorInvariance.gC a i b * ColorTensorInvariance.pairG b j k l +
        ColorTensorInvariance.gC a j b * ColorTensorInvariance.pairG i b k l +
        ColorTensorInvariance.gC a k b * ColorTensorInvariance.pairG i j b l +
        ColorTensorInvariance.gC a l b * ColorTensorInvariance.pairG i j k b)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      simp only [adjointMatrix_eq, pairColor_eq, ColorTensorInvariance.gC]
      ring
    _ = 0 := by rw [ColorTensorInvariance.pairG_invariant, mul_zero]

def colorVectorS : StateConfiguration 4 → ℂ := fun c => pairColor (c 0) (c 1) (c 2) (c 3)
def colorVectorT : StateConfiguration 4 → ℂ := fun c => pairColor (c 0) (c 2) (c 1) (c 3)
def colorVectorU : StateConfiguration 4 → ℂ := fun c => pairColor (c 0) (c 3) (c 1) (c 2)

theorem colorVectorS_singlet : IsSinglet colorVectorS := by
  intro a
  funext c
  rw [totalCharge_action, Fin.sum_univ_four]
  simp only [colorVectorS]
  simp only [Function.update, Fin.isValue, Fin.reduceEq, dite_true, dite_false, Pi.zero_apply]
  simpa only [Finset.sum_add_distrib] using pairColor_invariant a (c 0) (c 1) (c 2) (c 3)

theorem colorVectorT_singlet : IsSinglet colorVectorT := by
  intro a
  funext c
  rw [totalCharge_action, Fin.sum_univ_four]
  simp only [colorVectorT]
  simp only [Function.update, Fin.isValue, Fin.reduceEq, dite_true, dite_false, Pi.zero_apply]
  have h := pairColor_invariant a (c 0) (c 2) (c 1) (c 3)
  simp only [Finset.sum_add_distrib] at h
  linear_combination h

theorem colorVectorU_singlet : IsSinglet colorVectorU := by
  intro a
  funext c
  rw [totalCharge_action, Fin.sum_univ_four]
  simp only [colorVectorU]
  simp only [Function.update, Fin.isValue, Fin.reduceEq, dite_true, dite_false, Pi.zero_apply]
  have h := pairColor_invariant a (c 0) (c 3) (c 1) (c 2)
  simp only [Finset.sum_add_distrib] at h
  linear_combination h

def coefficientS (ε : Fin 4 → R4) : ℂ := -Complex.I *
  ((dot (pairCurrent ε 0 1) (pairCurrent ε 2 3) / denominator 0 1 +
    (dot (ε 0) (ε 2)*dot (ε 1) (ε 3)-dot (ε 0) (ε 3)*dot (ε 1) (ε 2)) : ℝ) : ℂ)
def coefficientT (ε : Fin 4 → R4) : ℂ := -Complex.I *
  ((dot (pairCurrent ε 0 2) (pairCurrent ε 1 3) / denominator 0 2 +
    (dot (ε 0) (ε 1)*dot (ε 2) (ε 3)-dot (ε 0) (ε 3)*dot (ε 1) (ε 2)) : ℝ) : ℂ)
def coefficientU (ε : Fin 4 → R4) : ℂ := -Complex.I *
  ((dot (pairCurrent ε 0 3) (pairCurrent ε 1 2) / denominator 0 3 +
    (dot (ε 0) (ε 1)*dot (ε 2) (ε 3)-dot (ε 0) (ε 2)*dot (ε 1) (ε 3)) : ℝ) : ℂ)

theorem colorFactor_cast (c : StateConfiguration 4) (i j k l : Fin 4) :
    (colorFactor c i j k l : ℂ) = pairColor (c i) (c j) (c k) (c l) := by
  simp only [colorFactor, pairColor, fC, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Every actual tree diagram lies in the span of the three invariant ff contractions. -/
theorem amplitude_color_decomposition (ε : Fin 4 → R4) :
    feynmanAmplitude ε = coefficientS ε • colorVectorS + coefficientT ε • colorVectorT +
      coefficientU ε • colorVectorU := by
  funext c
  rw [feynmanAmplitude_eq]
  simp only [strippedAmplitude, exchange, contact, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_div, colorFactor_cast, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, coefficientS, coefficientT, coefficientU, colorVectorS, colorVectorT, colorVectorU]
  ring

theorem amplitude_singlet (ε : Fin 4 → R4) : IsSinglet (feynmanAmplitude ε) := by
  intro a
  rw [amplitude_color_decomposition]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, colorVectorS_singlet a,
    colorVectorT_singlet a, colorVectorU_singlet a, smul_zero, add_zero]

theorem charge_amplitudeMatrix (a : ColorIndex) : totalCharge 4 a * amplitudeMatrix = 0 := by
  ext c h
  exact congrFun (amplitude_singlet (fun i => polarization i (h i)) a) c

theorem charge_rawDensity (a : ColorIndex) : totalCharge 4 a * rawDensity = 0 := by
  rw [rawDensity, ← Matrix.mul_assoc, charge_amplitudeMatrix, Matrix.zero_mul]

theorem rawDensity_charge (a : ColorIndex) : rawDensity * totalCharge 4 a = 0 := by
  have h := congrArg Matrix.conjTranspose (charge_rawDensity a)
  simpa only [Matrix.conjTranspose_mul, totalCharge_hermitian, Matrix.conjTranspose_zero,
    rawDensity_posSemidef.isHermitian.eq] using h

/-- The actual normalized four-gluon seed discharges both color-conservation premises. -/
theorem seed_color_conservation (a : ColorIndex) :
    totalCharge 4 a * seed = 0 ∧ seed * totalCharge 4 a = 0 := by
  simp only [seed, mul_smul_comm, smul_mul_assoc, charge_rawDensity, rawDensity_charge, smul_zero]
  exact ⟨trivial,trivial⟩

theorem grownSeed_color_conservation (n : ℕ) (a : ColorIndex) :
    totalCharge (4+n) a * grownSeed n = 0 ∧ grownSeed n * totalCharge (4+n) a = 0 :=
  grow_color_conservation (by omega) seed seed_color_conservation n a

/-- The explicit grown tree seed discharges the inclusive-kernel gauge-cancellation premises. -/
theorem grownSeed_gauge_cancellation (n : ℕ) (A B : Fin (4+n) → ℂ) (a b : ColorIndex) :
    SoftCurrentKernel.block (fun i j => -(1/2 : ℂ)*(A i-A j)*(B i-B j)) (grownSeed n) a b =
      (1/2 : ℂ) • SoftCurrentKernel.block (fun i j => A i*B j+B i*A j) (grownSeed n) a b := by
  apply SoftCurrentKernel.block_difference_kernel
  · exact (grownSeed_color_conservation n a).1
  · exact (grownSeed_color_conservation n b).2

#print axioms adjoint_commutator
#print axioms localAdjoint_action
#print axioms totalCharge_local_commutator
#print axioms emittedVector_singlet
#print axioms currentMatrix_intertwines
#print axioms inclusiveDensity_color_conservation
#print axioms amplitude_singlet
#print axioms seed_color_conservation
#print axioms grownSeed_color_conservation
#print axioms inclusiveDensity_reindexed_color_conservation
#print axioms grownSeed_gauge_cancellation
end Color.ColorConservation
