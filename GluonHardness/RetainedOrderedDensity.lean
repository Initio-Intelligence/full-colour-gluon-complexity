import GluonHardness.RetainedOrderedAmplitude

/-! The complete ordered-amplitude sum is the trace of the actual retained inclusive density. -/
noncomputable section
namespace Color.RetainedOrderedDensity
open FourGluonSeed MultiSoftOrderedCurrent MultiSoftOrderedLimit MultiSoftInclusiveLimit
open DepolarizationMixing DipoleWordBounds CurrentAmplitudeDensity RetainedGrowth ColorConservation
open RetainedOrderedAmplitude
open scoped Matrix MatrixOrder ComplexOrder BigOperators
variable {m : ℕ}

def densityEvolution (q : Fin m → R4) (E : Fin m → Fin 2 → R4) :
    (k : ℕ) → k≤m → StateMatrix (4+k)
  | 0, _ => rawDensity
  | k+1, hk => retainedInclusive (currentWeights q E (show k<m by omega))
      (densityEvolution q E k (show k≤m by omega))

theorem familyDensity_seed : familyDensity
    (fun a : Fin 4 → Fin 2 => fun c : StateConfiguration 4 =>
      feynmanAmplitude (fun i => polarization i (a i)) c)=rawDensity := by
  ext x y
  simp only [familyDensity,Matrix.sum_apply,outer_entry,rawDensity_entry]

theorem retainedAmplitude_density (q : Fin m → R4) (E : Fin m → Fin 2 → R4) :
    ∀ k (hk : k≤m), familyDensity (retainedAmplitude q E k hk)=densityEvolution q E k hk := by
  intro k
  induction k with
  | zero => intro hk; exact familyDensity_seed
  | succ k ih =>
    intro hk
    change familyDensity (amplitudeStep (currentWeights q E (show k<m by omega))
      (retainedAmplitude q E k (show k≤m by omega)))=_
    rw [amplitudeStep_density,ih]
    rfl

theorem familyDensity_trace {ι κ : Type*} [Fintype ι] [Fintype κ] (A : κ → ι → ℂ) :
    Matrix.trace (familyDensity A)=((∑ h : κ,∑ x : ι,Complex.normSq (A h x) : ℝ) : ℂ) := by
  simp only [Matrix.trace,familyDensity,Matrix.diag,Matrix.sum_apply,outer_entry,
    Complex.ofReal_sum,Complex.star_def,Complex.mul_conj]
  exact Finset.sum_comm

theorem restrict_full {α : Type*} (f : Fin (4+m) → α) : restrict (le_refl m) f=f := rfl

/-- Exact retained-color density interpretation of the complete inclusive ordered limit. -/
theorem orderedSquaredNorm_eq_trace (q : Fin m → R4) (E : Fin m → Fin 2 → R4) :
    (orderedSquaredNorm q E : ℂ)=Matrix.trace (densityEvolution q E m (le_refl m)) := by
  rw [←retainedAmplitude_density,familyDensity_trace]
  unfold orderedSquaredNorm
  simp only [orderedValue_eq_retained,restrict_full]

theorem densityEvolution_conservation (q : Fin m → R4) (E : Fin m → Fin 2 → R4) :
    ∀ k (hk : k≤m) (b : ColorIndex),
      totalCharge (4+k) b*densityEvolution q E k hk=0 ∧
        densityEvolution q E k hk*totalCharge (4+k) b=0 := by
  intro k
  induction k with
  | zero => intro hk b; exact ⟨charge_rawDensity b,rawDensity_charge b⟩
  | succ k ih =>
    intro hk b
    have hh := ih (show k≤m by omega) b
    exact inclusiveDensity_reindexed_color_conservation _ _ _ b hh.1 hh.2

theorem densityEvolution_posSemidef (q : Fin m → R4) (E : Fin m → Fin 2 → R4) :
    ∀ k (hk : k≤m), (densityEvolution q E k hk).PosSemidef := by
  intro k
  induction k with
  | zero => intro hk; exact rawDensity_posSemidef
  | succ k ih =>
    intro hk
    exact (InclusiveCurrent.inclusiveDensity_posSemidef _ _ _ (ih (show k≤m by omega))).submatrix _

theorem retainedInclusive_smul {r : ℕ} (u : Fin 2 → Fin r → ℂ) (s : ℂ) (ρ : StateMatrix r) :
    retainedInclusive u (s • ρ)=s • retainedInclusive u ρ := by
  simp only [retainedInclusive,InclusiveCurrent.inclusiveDensity,InclusiveCurrent.currentDensity,
    Matrix.mul_smul,Matrix.smul_mul,←smul_add]
  rfl

def normalizedDensityEvolution (q : Fin m → R4) (E : Fin m → Fin 2 → R4) :
    (k : ℕ) → k≤m → StateMatrix (4+k)
  | 0, _ => seed
  | k+1, hk => retainedInclusive (currentWeights q E (show k<m by omega))
      (normalizedDensityEvolution q E k (show k≤m by omega))

theorem rawDensity_eq_mass_seed : rawDensity=(mass : ℂ) • seed := by
  have hm : (mass : ℂ)≠0 := by exact_mod_cast ne_of_gt mass_pos
  ext x y
  simp only [seed,Matrix.smul_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_inv]
  rw [←mul_assoc,mul_inv_cancel₀ hm,one_mul]

theorem densityEvolution_eq_mass (q : Fin m → R4) (E : Fin m → Fin 2 → R4) :
    ∀ k (hk : k≤m), densityEvolution q E k hk=(mass : ℂ) • normalizedDensityEvolution q E k hk := by
  intro k
  induction k with
  | zero => intro hk; exact rawDensity_eq_mass_seed
  | succ k ih =>
    intro hk
    rw [densityEvolution,ih,retainedInclusive_smul]
    rfl

theorem orderedSquaredNorm_eq_normalized_trace (q : Fin m → R4) (E : Fin m → Fin 2 → R4) :
    (orderedSquaredNorm q E : ℂ)=(mass : ℂ)*Matrix.trace (normalizedDensityEvolution q E m (le_refl m)) := by
  rw [orderedSquaredNorm_eq_trace,densityEvolution_eq_mass,Matrix.trace_smul,smul_eq_mul]

#print axioms retainedAmplitude_density
#print axioms orderedSquaredNorm_eq_trace
#print axioms densityEvolution_conservation
#print axioms densityEvolution_posSemidef
#print axioms orderedSquaredNorm_eq_normalized_trace
end Color.RetainedOrderedDensity
