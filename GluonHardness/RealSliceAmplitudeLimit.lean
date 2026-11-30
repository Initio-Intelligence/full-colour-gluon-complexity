import GluonHardness.RealSliceOrderedMetric
import GluonHardness.TreeInclusiveBasis

/-! Actual inclusive Yang--Mills tree amplitudes recover the literal real-slice metric current in the ordered soft limit. -/
noncomputable section
namespace Color.RealSliceAmplitudeLimit
open FourGluonSeed RealDirectionGeneric RealSliceGeneric RealSliceChannelUnits RealSlicePhysicalBasis
open RealSliceOrderedMetric MultiSoftRecoil MultiSoftInclusiveLimit JointSoftRegularization
open SeedAngularCurrent RealSliceCurrent PolynomialCurrentPath Filter Topology
variable {m : ℕ}

def physicalObservable (parentZ parentW : ∀ j : ℕ, Fin 4 ⊕ Fin j) (u : ℂ) (s t : ℝ) (m : ℕ) : ℝ :=
  TreeInclusiveObservable.squaredNorm
    (fullMomenta (softDirections parentZ parentW u s m) (ratioEnergy (diagonal m t)))
    (fullPolarizations (softDirections parentZ parentW u s m) (softBasis parentZ parentW u s m)
      (ratioEnergy (diagonal m t))) 0

theorem physical_basis (parentZ parentW : ∀ j : ℕ, Fin 4 ⊕ Fin j) (u : ℂ) (s : ℝ)
    (e : Fin m → ℝ)
    (hn : dot (totalOutgoing (softDirections parentZ parentW u s m) e) ell≠0) :
    TreeInclusiveBasis.PhysicalBasis (fullMomenta (softDirections parentZ parentW u s m) e)
      (fullPolarizations (softDirections parentZ parentW u s m) (softBasis parentZ parentW u s m) e) := by
  intro i
  constructor
  · exact full_polarizations_transverse _ _ _ (softBasis_transverse parentZ parentW u s m) hn i
  · intro a b
    have hE : ∀ j a b, dot (softBasis parentZ parentW u s m j a) (softBasis parentZ parentW u s m j b)=
        if a=b then -1 else 0 := by
      intro j a b
      rw [softBasis_orthonormal]
      split_ifs <;> norm_num
    rw [full_polarizations_orthonormal _ _ _ hE]
    split_ifs <;> norm_num

theorem inclusive_metric_limit (parentZ parentW : ∀ j : ℕ, Fin 4 ⊕ Fin j) (u : ℂ) (s : ℝ)
    (hl : Legal (Zpath hardZ hardW parentZ parentW u) (Wpath hardZ hardW parentZ parentW u) m s) :
    Tendsto (fun t : ℝ => ((t^(m*(m+1))*physicalObservable parentZ parentW u s t m : ℝ) : ℂ))
      (𝓝[≠] 0)
      (𝓝 ((mass : ℂ)*Matrix.trace (PolynomialCurrentPath.metric (Zpath hardZ hardW parentZ parentW u)
        (Wpath hardZ hardW parentZ parentW u) seed (s : ℂ) m))) := by
  have hh := (Complex.continuous_ofReal.tendsto _).comp
    (inclusive_diagonal_power_limit (softDirections parentZ parentW u s m)
      (softBasis parentZ parentW u s m) (separation parentZ parentW u s m hl)
      (softBasis_transverse parentZ parentW u s m))
  rw [orderedSquaredNorm_eq_metric_trace parentZ parentW u s hl] at hh
  exact hh

theorem normalized_metric_limit (parentZ parentW : ∀ j : ℕ, Fin 4 ⊕ Fin j) (u : ℂ) (s : ℝ)
    (hl : Legal (Zpath hardZ hardW parentZ parentW u) (Wpath hardZ hardW parentZ parentW u) m s) :
    Tendsto (fun t : ℝ => (((t^(m*(m+1))/mass)*physicalObservable parentZ parentW u s t m : ℝ) : ℂ))
      (𝓝[≠] 0)
      (𝓝 (Matrix.trace (PolynomialCurrentPath.metric (Zpath hardZ hardW parentZ parentW u)
        (Wpath hardZ hardW parentZ parentW u) seed (s : ℂ) m))) := by
  have hm : (mass : ℂ)≠0 := by exact_mod_cast ne_of_gt mass_pos
  have hh := (inclusive_metric_limit parentZ parentW u s hl).div_const (mass : ℂ)
  rw [mul_div_cancel_left₀ _ hm] at hh
  apply hh.congr'
  exact Filter.Eventually.of_forall (fun t => by dsimp only; push_cast; ring)

theorem eventually_momenta_nonzero (q : Fin m → R4)
    (hq : MultiSoftChannelUnits.DirectionSeparation q) :
    ∀ᶠ v in punctured m, ∀ i : Fin (4+m), fullMomenta q (ratioEnergy v) i≠0 := by
  have hh : ∀ h : Fin 4, ∀ᶠ v in punctured m,
      MultiSoftJointChannels.jointMomenta q v (Sum.inl h) 0≠0 := by
    intro h
    have hc := continuousAt_pi.mp (continuousAt_pi.mp (MultiSoftJointChannels.jointMomenta_continuousAt q)
      (Sum.inl h)) (0 : Fin 4)
    have hzero : MultiSoftJointChannels.jointMomenta q 0 (Sum.inl h) 0≠0 := by
      change MultiSoftRecoil.momenta q (ratioEnergy 0) (Sum.inl h) 0≠0
      rw [ratioEnergy_zero,seed_at_zero]
      fin_cases h <;> norm_num [momentum]
    exact (hc.eventually_ne hzero).filter_mono nhdsWithin_le_nhds
  filter_upwards [Filter.eventually_all.mpr hh,self_mem_nhdsWithin] with v hv haxes
  intro i
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective i
  cases z with
  | inl h =>
    intro he
    apply hv h
    have ht := congrFun he (0 : Fin 4)
    simpa only [fullMomenta,Function.comp_apply,Equiv.symm_apply_apply,MultiSoftJointChannels.jointMomenta,Pi.zero_apply] using ht
  | inr j =>
    simp only [fullMomenta,Function.comp_apply,Equiv.symm_apply_apply,MultiSoftRecoil.momenta]
    apply smul_ne_zero
    · exact Finset.prod_ne_zero_iff.mpr (fun a _ => haxes a)
    · intro he
      have hd := hq.hard 0 j
      apply hd
      simp [he,dot]

theorem eventually_physical_kinematics (parentZ parentW : ∀ j : ℕ, Fin 4 ⊕ Fin j)
    (u : ℂ) (s : ℝ)
    (hl : Legal (Zpath hardZ hardW parentZ parentW u) (Wpath hardZ hardW parentZ parentW u) m s) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      (∑ i, fullMomenta (softDirections parentZ parentW u s m) (ratioEnergy (diagonal m t)) i)=0 ∧
      (∀ i, dot (fullMomenta (softDirections parentZ parentW u s m) (ratioEnergy (diagonal m t)) i)
        (fullMomenta (softDirections parentZ parentW u s m) (ratioEnergy (diagonal m t)) i)=0) ∧
      (∀ i, fullMomenta (softDirections parentZ parentW u s m) (ratioEnergy (diagonal m t)) i≠0) ∧
      TreeInclusiveBasis.PhysicalBasis
        (fullMomenta (softDirections parentZ parentW u s m) (ratioEnergy (diagonal m t)))
        (fullPolarizations (softDirections parentZ parentW u s m) (softBasis parentZ parentW u s m)
          (ratioEnergy (diagonal m t))) := by
  let q := softDirections parentZ parentW u s m
  have hsep := separation parentZ parentW u s m hl
  have hd := (diagonal_tendsto m).eventually
    ((MultiSoftJointChannels.denominator_nonzero q).filter_mono nhdsWithin_le_nhds)
  have hn := (diagonal_tendsto m).eventually (eventually_momenta_nonzero q hsep)
  filter_upwards [hd,hn] with t ht hnt
  exact ⟨full_conservation q _,full_null q _ hsep.null ht,hnt,physical_basis parentZ parentW u s _ ht⟩

#print axioms physical_basis
#print axioms inclusive_metric_limit
#print axioms normalized_metric_limit
#print axioms eventually_physical_kinematics
end Color.RealSliceAmplitudeLimit
