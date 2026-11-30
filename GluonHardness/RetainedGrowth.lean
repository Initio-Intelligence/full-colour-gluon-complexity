import GluonHardness.SplittingChannel

/-! Retaining each fresh adjoint color grows the actual correlated state space. -/
noncomputable section
namespace Color.RetainedGrowth
open DipoleWordBounds DepolarizationMixing SplittingChannel DipoleDuality
open scoped Matrix MatrixOrder ComplexOrder

/-- Append the fresh color as the last site, preserving every old site index. -/
def configurationSuccEquiv (r : ℕ) :
    (StateConfiguration r × ColorIndex) ≃ StateConfiguration (r+1) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (r+1) => ColorIndex))

theorem configurationSuccEquiv_old (r : ℕ) (x : StateConfiguration r) (a : ColorIndex)
    (i : Fin r) : configurationSuccEquiv r (x,a) i.castSucc = x i := by
  simp [configurationSuccEquiv, Fin.snocEquiv]

theorem configurationSuccEquiv_fresh (r : ℕ) (x : StateConfiguration r) (a : ColorIndex) :
    configurationSuccEquiv r (x,a) (Fin.last r) = a := by
  simp [configurationSuccEquiv, Fin.snocEquiv]

/-- Retained splitting followed by the explicit configuration reindexing. -/
def retainSplit {r : ℕ} (i : Fin r) (ρ : StateMatrix r) : StateMatrix (r+1) :=
  (splittingDensity i ρ).submatrix (configurationSuccEquiv r).symm (configurationSuccEquiv r).symm

theorem retainSplit_entry {r : ℕ} (i : Fin r) (ρ : StateMatrix r)
    (x y : StateConfiguration r) (a b : ColorIndex) :
    retainSplit i ρ (configurationSuccEquiv r (x,a)) (configurationSuccEquiv r (y,b)) =
      (localAdjoint i a * ρ * localAdjoint i b) x y / 3 := by
  simp only [retainSplit, Matrix.submatrix_apply, Equiv.symm_apply_apply, splittingDensity_entry]

theorem retainSplit_posSemidef {r : ℕ} (i : Fin r) (ρ : StateMatrix r)
    (hρ : ρ.PosSemidef) : (retainSplit i ρ).PosSemidef :=
  (splittingDensity_posSemidef i ρ hρ).submatrix _

theorem reindex_trace (r : ℕ)
    (R : Matrix (StateConfiguration r × ColorIndex) (StateConfiguration r × ColorIndex) ℂ) :
    Matrix.trace (R.submatrix (configurationSuccEquiv r).symm (configurationSuccEquiv r).symm) =
      Matrix.trace R := by
  exact (configurationSuccEquiv r).symm.sum_comp (fun x => R x x)

theorem retainSplit_trace {r : ℕ} (i : Fin r) (ρ : StateMatrix r) :
    Matrix.trace (retainSplit i ρ) = Matrix.trace ρ := by
  rw [retainSplit, reindex_trace, splittingDensity_trace]

/-- Repeatedly split site zero and retain the fresh color as the new last site. -/
def grow {r : ℕ} (hr : 0 < r) (ρ : StateMatrix r) : (n : ℕ) → StateMatrix (r+n)
  | 0 => ρ
  | n+1 => retainSplit (⟨0,by omega⟩ : Fin (r+n)) (grow hr ρ n)

theorem grow_posSemidef {r : ℕ} (hr : 0 < r) (ρ : StateMatrix r)
    (hρ : ρ.PosSemidef) (n : ℕ) : (grow hr ρ n).PosSemidef := by
  induction n with
  | zero => exact hρ
  | succ n ih => exact retainSplit_posSemidef _ _ ih

theorem grow_trace {r : ℕ} (hr : 0 < r) (ρ : StateMatrix r) (n : ℕ) :
    Matrix.trace (grow hr ρ n) = Matrix.trace ρ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [grow, retainSplit_trace, ih]

/-- The actual existing symmetrized emission block, with its fresh color retained. -/
def retainedEmission {r : ℕ} (i : Fin r) (ρ : StateMatrix r) : StateMatrix (r+1) :=
  (emissionDensity i i ρ).submatrix (configurationSuccEquiv r).symm (configurationSuccEquiv r).symm

theorem retainSplit_eq_emission {r : ℕ} (i : Fin r) (ρ : StateMatrix r) :
    retainSplit i ρ = (1 / (6 : ℂ)) • retainedEmission i ρ := by
  rw [retainSplit, splittingDensity_eq_emission]
  rfl

theorem retainedEmission_smul {r : ℕ} (i : Fin r) (c : ℂ) (ρ : StateMatrix r) :
    retainedEmission i (c • ρ) = c • retainedEmission i ρ := by
  ext x y
  simp only [retainedEmission, Matrix.submatrix_apply, emissionDensity,
    mul_smul_comm, smul_mul_assoc, ← smul_add, Matrix.smul_apply]

def emissionGrowth {r : ℕ} (hr : 0 < r) (ρ : StateMatrix r) : (n : ℕ) → StateMatrix (r+n)
  | 0 => ρ
  | n+1 => retainedEmission (⟨0,by omega⟩ : Fin (r+n)) (emissionGrowth hr ρ n)

/-- Exact cumulative normalization for n actual retained same-parent blocks. -/
theorem grow_eq_normalized_emission {r : ℕ} (hr : 0 < r) (ρ : StateMatrix r) (n : ℕ) :
    grow hr ρ n = (1 / (6 : ℂ))^n • emissionGrowth hr ρ n := by
  induction n with
  | zero => simp [grow, emissionGrowth]
  | succ n ih =>
    rw [grow, ih, retainSplit_eq_emission, retainedEmission_smul, smul_smul,
      ← pow_succ']
    rfl

theorem emissionGrowth_trace {r : ℕ} (hr : 0 < r) (ρ : StateMatrix r) (n : ℕ) :
    Matrix.trace (emissionGrowth hr ρ n) = (6 : ℂ)^n * Matrix.trace ρ := by
  have ht := grow_trace hr ρ n
  rw [grow_eq_normalized_emission, Matrix.trace_smul, smul_eq_mul] at ht
  have hc : (6 : ℂ)^n * (1 / (6 : ℂ))^n = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ = (6 : ℂ)^n * ((1 / (6 : ℂ))^n * Matrix.trace (emissionGrowth hr ρ n)) := by
      rw [← mul_assoc, hc, one_mul]
    _ = _ := by rw [ht]

/-- Explicit construction from any four-site seed; no new state-existence premise. -/
def growFour (ρ : StateMatrix 4) (n : ℕ) : StateMatrix (4+n) := grow (by omega) ρ n

theorem growFour_density (ρ : StateMatrix 4) (hρ : ρ.PosSemidef)
    (ht : Matrix.trace ρ = 1) (n : ℕ) :
    (growFour ρ n).PosSemidef ∧ Matrix.trace (growFour ρ n) = 1 := by
  exact ⟨grow_posSemidef (by omega) ρ hρ n, (grow_trace (by omega) ρ n).trans ht⟩

/-- The constructed grown density can enter the proved local-pass word approximation. -/
theorem growFour_localPass_word_error (ρ : StateMatrix 4) (hρ : ρ.PosSemidef)
    (ht : Matrix.trace ρ = 1) (n : ℕ) (w : List (Fin (4+n) × Fin (4+n))) (L k : ℕ)
    (hk : L + mixingGuard (4+n) w.length ≤ k) :
    ‖Matrix.trace (((LocalChannelPass.localPass (4+n))^[k] (growFour ρ n)) * wordObservable w) -
      Matrix.trace (wordObservable w) / (8 : ℂ)^(4+n)‖ ≤ (1 / 2 : ℝ)^L := by
  obtain ⟨hp,ht'⟩ := growFour_density ρ hρ ht n
  exact LocalChannelPass.localPass_word_error_le_dyadic w L k (growFour ρ n) hp ht' hk

#print axioms configurationSuccEquiv
#print axioms retainSplit_entry
#print axioms retainSplit_posSemidef
#print axioms retainSplit_trace
#print axioms grow_eq_normalized_emission
#print axioms growFour_density
#print axioms emissionGrowth_trace
#print axioms growFour_localPass_word_error
end Color.RetainedGrowth
