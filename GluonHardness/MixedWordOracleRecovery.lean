import GluonHardness.SeedSelectedSchedule
import GluonHardness.SeedOracleRecovery

/-! Finite admissible full-amplitude queries recover the literal mixed seed word.
This is an analytic, finite-query theorem, not an encoded runtime theorem. -/
noncomputable section
namespace Color.MixedWordOracleRecovery
open DipoleWordBounds DepolarizationMixing SeedColorReduction SeedSelectedSchedule
open SeedAngularCurrent SeedRealCurrentRecovery SeedPhysicalRecovery SeedOracleRecovery
open RealSliceFiniteQuery

 theorem rescale_error (z target : ℂ) (e : ℕ) (ε : ℝ)
    (hz : ‖z-(6 : ℂ)^e*target‖ ≤ ε) :
    |(z/(6 : ℂ)^e).re-target.re| ≤ ε := by
  have hC : 1≤‖(6 : ℂ)^e‖ := by
    rw [norm_pow]
    exact one_le_pow₀ (by norm_num)
  have hne : (6 : ℂ)^e≠0 := pow_ne_zero _ (by norm_num)
  have he : z/(6 : ℂ)^e-target = (z-(6 : ℂ)^e*target)/(6 : ℂ)^e := by
    field_simp
  calc
    _ ≤ ‖z/(6 : ℂ)^e-target‖ := Complex.abs_re_le_norm _
    _ = ‖z-(6 : ℂ)^e*target‖/‖(6 : ℂ)^e‖ := by rw [he,norm_div]
    _ ≤ ‖z-(6 : ℂ)^e*target‖ := div_le_self (norm_nonneg _) hC
    _ ≤ ε := hz

def emissionCount (r mix : ℕ) (w : List (Fin r × Fin r)) : ℕ := r-4+r*mix+w.length

def mixedValue (r : ℕ) (hr : 4≤r) (mix : ℕ) (w : List (Fin r × Fin r)) : ℝ :=
  (Matrix.trace ((LocalChannelPass.localPass r)^[mix] (seedAt r hr)*wordObservable w)).re

def recoveredWord (r mix : ℕ) (w : List (Fin r × Fin r))
    (parentZ parentW : ∀ n, Fin 4 ⊕ Fin n)
    (j : Fin (outerCount (emissionCount r mix w)) → ℕ)
    (s : Fin (outerCount (emissionCount r mix w)) → Fin (innerCount (emissionCount r mix w)) → ℕ)
    (energy : ℕ)
    (answers : Fin (outerCount (emissionCount r mix w)) → Fin (innerCount (emissionCount r mix w)) → ℝ) : ℝ :=
  (recovered parentZ parentW (emissionCount r mix w) j (fun i a => (s i a : ℂ))
    (fun i a => rescaleAnswer (emissionCount r mix w) energy (answers i a))/(6 : ℂ)^(r-4+r*mix)).re

 theorem exists_recovery (r : ℕ) (hr : 4≤r) (mix : ℕ) (w : List (Fin r × Fin r))
    (L energy precision : ℕ)
    (hk : L+softGuard (emissionCount r mix w)≤energy)
    (hp : L+oracleGuard (emissionCount r mix w)≤precision) :
    ∃ parentZ parentW : ∀ n, Fin 4 ⊕ Fin n,
    ∃ j : Fin (outerCount (emissionCount r mix w)) → ℕ,
    ∃ s : Fin (outerCount (emissionCount r mix w)) → Fin (innerCount (emissionCount r mix w)) → ℕ,
      Function.Injective j ∧ (∀ i,j i≤2*outerCount (emissionCount r mix w)) ∧
      (∀ i a,s i a≤2*innerCount (emissionCount r mix w)) ∧ (∀ i,Function.Injective (s i)) ∧
      (∀ i a, Admissible
        (queryMomenta parentZ parentW (j i) (s i a) energy (emissionCount r mix w))
        (queryBasis parentZ parentW (j i) (s i a) energy (emissionCount r mix w))) ∧
      (∀ i a, ∃ (d : ℤ) (z : Fin (4+emissionCount r mix w) → Fin 4 → ℤ),
        0<d ∧ d≤(2 : ℤ)^MultiSoftRationalEncoding.encodingHeight (emissionCount r mix w) energy
          (directionBits (emissionCount r mix w)) ∧
        (∀ b μ, |z b μ|≤(2 : ℤ)^MultiSoftRationalEncoding.encodingHeight (emissionCount r mix w)
          energy (directionBits (emissionCount r mix w))) ∧
        (∀ b,RationalRecoilBridge.realify (fun μ => (z b μ : ℚ)/(d : ℚ))=
          queryMomenta parentZ parentW (j i) (s i a) energy (emissionCount r mix w) b)) ∧
      ∀ answers : Fin (outerCount (emissionCount r mix w)) → Fin (innerCount (emissionCount r mix w)) → ℝ,
        (∀ i a, |answers i a-rawValue parentZ parentW (emissionCount r mix w) (j i) (s i a) energy|≤
          (1/2 : ℝ)^precision*rawValue parentZ parentW (emissionCount r mix w) (j i) (s i a) energy) →
        |recoveredWord r mix w parentZ parentW j s energy answers-mixedValue r hr mix w|≤(1/2 : ℝ)^L := by
  obtain ⟨parentZ,parentW,hschedule⟩ := SeedSelectedSchedule.exists_schedule r hr mix w
  obtain ⟨j,s,hj,hjb,hsb,hs,hadm,hrat,hrec⟩ :=
    SeedOracleRecovery.exists_recovery parentZ parentW (emissionCount r mix w) L energy precision hk hp
  refine ⟨parentZ,parentW,j,s,hj,hjb,hsb,hs,hadm,hrat,?_⟩
  intro answers ha
  have he := hrec answers ha
  change ‖_-Matrix.trace (AngularCurrentLimit.selectedEvolution parentZ parentW FourGluonSeed.seed
    (r-4+r*mix+w.length))‖≤_ at he
  rw [hschedule] at he
  exact rescale_error _ _ _ _ he

/-- The exact number of scalar oracle answers in the finite recovery grid. -/
theorem query_count (n : ℕ) :
    Fintype.card (Fin (outerCount n) × Fin (innerCount n)) =
      (2*(4+n)*n*(n+1)+1)*(2*(4+n)*n+1) := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  rfl

#print axioms query_count
#print axioms rescale_error
#print axioms exists_recovery
end Color.MixedWordOracleRecovery
