import GluonHardness.RetainedOrderedDensity
import GluonHardness.RealSlicePhysicalBasis

/-! Literal real-slice ordered inclusive amplitudes equal the existing metric-current trace. -/
noncomputable section
namespace Color.RealSliceOrderedMetric
open FourGluonSeed RealDirectionGeneric RealSliceGeneric RealSliceChannelUnits RealSlicePhysicalBasis
open RetainedOrderedAmplitude RetainedOrderedDensity CurrentAmplitudeDensity PhysicalCurrentMetric
open MultiSoftOrderedCurrent DepolarizationMixing DipoleWordBounds ColorConservation
open SeedAngularCurrent RealSliceCurrent PolynomialCurrentPath
open scoped Matrix BigOperators
variable {m k : ℕ}

 theorem prefixIndex_hard (hk : k≤m) (i : Fin 4) :
    prefixIndex hk (hardLabel k i)=hardLabel m i := rfl

theorem prefixIndex_soft (hk : k≤m) (i : Fin k) :
    prefixIndex hk (softLabel k i)=softLabel m ⟨i.val,by omega⟩ := rfl

theorem earlierLabel_prefixIndex (hk : k≤m) (i : Fin (4+k)) :
    earlierLabel (prefixIndex hk i)=earlierLabel i := by
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective i
  cases z with
  | inl h =>
    change earlierLabel (prefixIndex hk (hardLabel k h))=earlierLabel (hardLabel k h)
    rw [prefixIndex_hard]
    simp only [earlierLabel,hardLabel,Equiv.symm_apply_apply,Sum.map_inl,id_eq]
  | inr j =>
    change earlierLabel (prefixIndex hk (softLabel k j))=earlierLabel (softLabel k j)
    rw [prefixIndex_soft]
    simp only [earlierLabel,softLabel,Equiv.symm_apply_apply,Sum.map_inr]

def legScale (i : Fin (4+k)) : ℝ :=
  match finSumFinEquiv.symm i with
  | .inl h => if h.val<2 then -1/2 else 1/2
  | .inr _ => 1

theorem legScale_ne_zero (i : Fin (4+k)) : legScale i≠0 := by
  unfold legScale
  split <;> (try split_ifs) <;> norm_num

theorem momentum_scaled (h : Fin 4) :
    momentum h=(if h.val<2 then (-1/2 : ℝ) else 1/2) • realDirection (hardZ h) := by
  rw [hard_direction,smul_smul]
  split_ifs <;> norm_num

theorem reference_scaled (parentZ parentW : ∀ j : ℕ, Fin 4 ⊕ Fin j) (u s : ℂ)
    (hk : k≤m) (i : Fin (4+k)) :
    referenceMomentum (softDirections parentZ parentW u s m) (prefixIndex hk i)=
      legScale i • realDirection (coordinates parentZ parentW u s m (prefixIndex hk i)) := by
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective i
  cases z with
  | inl h =>
    change referenceMomentum _ (prefixIndex hk (hardLabel k h))=_
    rw [prefixIndex_hard]
    simp only [referenceMomentum,hardLabel,Equiv.symm_apply_apply,Sum.elim_inl,
      legScale]
    have he : coordinates parentZ parentW u s m (prefixIndex hk (finSumFinEquiv (Sum.inl h)))=hardZ h := by
      change coordinates parentZ parentW u s m (prefixIndex hk (hardLabel k h))=hardZ h
      rw [prefixIndex_hard,coordinates_hard]
    rw [he]
    exact momentum_scaled h
  | inr j =>
    change referenceMomentum _ (prefixIndex hk (softLabel k j))=_
    rw [prefixIndex_soft]
    simp only [referenceMomentum,softLabel,Equiv.symm_apply_apply,Sum.elim_inr,legScale,one_smul]
    rfl

theorem complexVector_smul (a : ℝ) (P : R4) : complexVector (a • P)=(a : ℂ) • complexVector P := by
  ext μ
  simp [complexVector]

theorem reference_direction (parentZ parentW : ∀ j : ℕ, Fin 4 ⊕ Fin j) (u : ℂ) (s : ℝ)
    (hk : k≤m) (i : Fin (4+k)) :
    complexVector (referenceMomentum (softDirections parentZ parentW u s m) (prefixIndex hk i))=
      (legScale i : ℂ) • SoftCurrentKernel.direction
        ((Zpath hardZ hardW parentZ parentW u (earlierLabel i)).eval (s : ℂ))
        ((Wpath hardZ hardW parentZ parentW u (earlierLabel i)).eval (s : ℂ)) := by
  rw [reference_scaled,complexVector_smul]
  have hh := coordinates_direction parentZ parentW u s m (prefixIndex hk i)
  rw [earlierLabel_prefixIndex hk i] at hh
  exact congrArg (fun P => (legScale i : ℂ) • P) hh

theorem soft_direction (parentZ parentW : ∀ j : ℕ, Fin 4 ⊕ Fin j) (u : ℂ) (s : ℝ)
    (hk : k<m) :
    complexVector (softDirections parentZ parentW u s m ⟨k,hk⟩)=SoftCurrentKernel.direction
      ((Zpath hardZ hardW parentZ parentW u (.inr k)).eval (s : ℂ))
      ((Wpath hardZ hardW parentZ parentW u (.inr k)).eval (s : ℂ)) := by
  change SoftVertexLemma.complexify (realDirection (coordinates parentZ parentW u s m (softLabel m ⟨k,hk⟩))) = _
  simpa only [earlierLabel,softLabel,Equiv.symm_apply_apply,Sum.map_inr]
    using coordinates_direction parentZ parentW u s m (softLabel m ⟨k,hk⟩)

theorem reference_pairing {q : Fin m → R4} (hq : MultiSoftChannelUnits.DirectionSeparation q)
    (hk : k<m) (i : Fin (4+k)) :
    dot (referenceMomentum q (prefixIndex (show k≤m by omega) i)) (q ⟨k,hk⟩)≠0 := by
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective i
  cases z with
  | inl h =>
    change dot (referenceMomentum q (prefixIndex _ (hardLabel k h))) _≠0
    rw [prefixIndex_hard]
    simpa only [referenceMomentum,hardLabel,Equiv.symm_apply_apply,Sum.elim_inl] using hq.hard h ⟨k,hk⟩
  | inr j =>
    change dot (referenceMomentum q (prefixIndex _ (softLabel k j))) _≠0
    rw [prefixIndex_soft]
    simp only [referenceMomentum,softLabel,Equiv.symm_apply_apply,Sum.elim_inr]
    apply hq.pair
    intro he
    have hv := congrArg Fin.val he
    change j.val=k at hv
    omega

theorem retained_step_eq_metric (parentZ parentW : ∀ j : ℕ, Fin 4 ⊕ Fin j)
    (u : ℂ) (s : ℝ) (hk : k<m)
    (hl : Legal (Zpath hardZ hardW parentZ parentW u) (Wpath hardZ hardW parentZ parentW u) m s)
    (ρ : StateMatrix (4+k)) (hρ : ∀ b, totalCharge (4+k) b*ρ=0 ∧ ρ*totalCharge (4+k) b=0) :
    retainedInclusive (currentWeights (softDirections parentZ parentW u s m)
      (softBasis parentZ parentW u s m) hk) ρ =
    MetricCurrentEvolution.retainedMetric
      (fun i => (Zpath hardZ hardW parentZ parentW u (earlierLabel i)).eval (s : ℂ))
      (fun i => (Wpath hardZ hardW parentZ parentW u (earlierLabel i)).eval (s : ℂ))
      ((Zpath hardZ hardW parentZ parentW u (.inr k)).eval (s : ℂ))
      ((Wpath hardZ hardW parentZ parentW u (.inr k)).eval (s : ℂ)) ρ := by
  have hsep := separation parentZ parentW u s m hl
  apply retainedInclusive_eq_metric (scale := fun i : Fin (4+k) => (legScale i : ℂ))
    (fun i => referenceMomentum (softDirections parentZ parentW u s m) (prefixIndex (show k≤m by omega) i))
    (softDirections parentZ parentW u s m ⟨k,hk⟩) (softBasis parentZ parentW u s m ⟨k,hk⟩)
    (hsep.null ⟨k,hk⟩)
  · exact ne_of_gt (energy_pos _)
  · exact softBasis_transverse parentZ parentW u s m ⟨k,hk⟩
  · exact basis_time _
  · exact softBasis_orthonormal parentZ parentW u s m ⟨k,hk⟩
  · exact reference_pairing hsep hk
  · exact hρ
  · intro i
    exact_mod_cast legScale_ne_zero i
  · exact reference_direction parentZ parentW u s (show k≤m by omega)
  · exact soft_direction parentZ parentW u s hk

theorem normalized_conservation (q : Fin m → R4) (E : Fin m → Fin 2 → R4) :
    ∀ k (hk : k≤m) (b : ColorIndex),
      totalCharge (4+k) b*normalizedDensityEvolution q E k hk=0 ∧
        normalizedDensityEvolution q E k hk*totalCharge (4+k) b=0 := by
  intro k
  induction k with
  | zero => intro hk b; exact seed_color_conservation b
  | succ k ih =>
    intro hk b
    have hh := ih (show k≤m by omega) b
    exact inclusiveDensity_reindexed_color_conservation _ _ _ b hh.1 hh.2

theorem normalizedDensity_eq_metric (parentZ parentW : ∀ j : ℕ, Fin 4 ⊕ Fin j)
    (u : ℂ) (s : ℝ)
    (hl : Legal (Zpath hardZ hardW parentZ parentW u) (Wpath hardZ hardW parentZ parentW u) m s) :
    ∀ k (hk : k≤m), normalizedDensityEvolution (softDirections parentZ parentW u s m)
      (softBasis parentZ parentW u s m) k hk =
      PolynomialCurrentPath.metric (Zpath hardZ hardW parentZ parentW u)
        (Wpath hardZ hardW parentZ parentW u) seed (s : ℂ) k := by
  intro k
  induction k with
  | zero => intro hk; rfl
  | succ k ih =>
    intro hk
    rw [normalizedDensityEvolution,retained_step_eq_metric parentZ parentW u s (show k<m by omega) hl _
      (normalized_conservation _ _ k (show k≤m by omega)),ih]
    rfl

theorem orderedSquaredNorm_eq_metric_trace (parentZ parentW : ∀ j : ℕ, Fin 4 ⊕ Fin j)
    (u : ℂ) (s : ℝ)
    (hl : Legal (Zpath hardZ hardW parentZ parentW u) (Wpath hardZ hardW parentZ parentW u) m s) :
    (MultiSoftInclusiveLimit.orderedSquaredNorm (softDirections parentZ parentW u s m)
      (softBasis parentZ parentW u s m) : ℂ)=
      (mass : ℂ)*Matrix.trace (PolynomialCurrentPath.metric (Zpath hardZ hardW parentZ parentW u)
        (Wpath hardZ hardW parentZ parentW u) seed (s : ℂ) m) := by
  rw [orderedSquaredNorm_eq_normalized_trace,normalizedDensity_eq_metric parentZ parentW u s hl]

#print axioms reference_direction
#print axioms reference_pairing
#print axioms retained_step_eq_metric
#print axioms normalizedDensity_eq_metric
#print axioms orderedSquaredNorm_eq_metric_trace
end Color.RealSliceOrderedMetric
