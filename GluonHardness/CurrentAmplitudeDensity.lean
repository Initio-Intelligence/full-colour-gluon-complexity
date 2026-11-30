import GluonHardness.ColorConservation

/-! Exact amplitude outer-product realization of the retained inclusive current channel. -/
noncomputable section
namespace Color.CurrentAmplitudeDensity
open DipoleWordBounds DepolarizationMixing InclusiveCurrent RetainedGrowth ColorConservation
open scoped Matrix BigOperators

def outer {ι : Type*} (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec ψ (star ψ)

def familyDensity {ι κ : Type*} [Fintype κ] (A : κ → ι → ℂ) : Matrix ι ι ℂ := ∑ h, outer (A h)

theorem outer_entry {ι : Type*} (ψ : ι → ℂ) (x y : ι) : outer ψ x y=ψ x*star (ψ y) := rfl

theorem outer_neg {ι : Type*} (ψ : ι → ℂ) : outer (-ψ)=outer ψ := by
  ext x y
  simp [outer_entry]

theorem outer_mulVec {ι κ : Type*} [Fintype ι] (M : Matrix κ ι ℂ) (ψ : ι → ℂ) :
    outer (M *ᵥ ψ)=M*outer ψ*M.conjTranspose := by
  rw [outer,outer,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
  congr 1
  funext y
  simp only [Matrix.mulVec,Matrix.vecMul,dotProduct,Pi.star_apply,star_sum,star_mul,
    Matrix.conjTranspose_apply]

theorem familyDensity_linear {ι κ τ : Type*} [Fintype ι] [Fintype τ]
    (M : Matrix κ ι ℂ) (A : τ → ι → ℂ) :
    familyDensity (fun h => M *ᵥ A h)=M*familyDensity A*M.conjTranspose := by
  simp only [familyDensity,outer_mulVec,Matrix.mul_sum,Matrix.sum_mul]

def retainedInclusive {r : ℕ} (u : Fin 2 → Fin r → ℂ) (ρ : StateMatrix r) : StateMatrix (r+1) :=
  (inclusiveDensity (u 0) (u 1) ρ).submatrix
    (configurationSuccEquiv r).symm (configurationSuccEquiv r).symm

def amplitudeStep {r : ℕ} (u : Fin 2 → Fin r → ℂ)
    (A : (Fin r → Fin 2) → StateConfiguration r → ℂ) :
    (Fin (r+1) → Fin 2) → StateConfiguration (r+1) → ℂ :=
  fun h x => -((currentMatrix (u (h (Fin.last r)))) *ᵥ A (Fin.init h))
    ((configurationSuccEquiv r).symm x)

theorem amplitudeStep_density {r : ℕ} (u : Fin 2 → Fin r → ℂ)
    (A : (Fin r → Fin 2) → StateConfiguration r → ℂ) :
    familyDensity (amplitudeStep u A)=retainedInclusive u (familyDensity A) := by
  ext x y
  simp only [familyDensity,Matrix.sum_apply,outer_entry,amplitudeStep,star_neg,neg_mul_neg]
  let e : ((Fin r → Fin 2) × Fin 2) ≃ (Fin (r+1) → Fin 2) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (r+1) => Fin 2))
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  have he (h : Fin r → Fin 2) (b : Fin 2) : e (h,b)=Fin.snoc h b := rfl
  simp only [he,Fin.snoc_last,Fin.init_snoc]
  rw [Finset.sum_comm]
  have hb (b : Fin 2) :
      (∑ h : Fin r → Fin 2, (currentMatrix (u b) *ᵥ A h) ((configurationSuccEquiv r).symm x) *
        star ((currentMatrix (u b) *ᵥ A h) ((configurationSuccEquiv r).symm y))) =
      currentDensity (u b) (familyDensity A) ((configurationSuccEquiv r).symm x)
        ((configurationSuccEquiv r).symm y) := by
    have hh := congrFun (congrFun (familyDensity_linear (currentMatrix (u b)) A)
      ((configurationSuccEquiv r).symm x)) ((configurationSuccEquiv r).symm y)
    simpa only [familyDensity,Matrix.sum_apply,outer_entry,currentDensity] using hh
  simp only [hb,Fin.sum_univ_two,retainedInclusive,inclusiveDensity,Matrix.submatrix_apply,
    Matrix.add_apply,familyDensity]

#print axioms outer_mulVec
#print axioms familyDensity_linear
#print axioms amplitudeStep_density
end Color.CurrentAmplitudeDensity
