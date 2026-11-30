import GluonHardness.MultiSoftPrefixBoundary
import GluonHardness.MultiSoftPrefixNormalization
import GluonHardness.JointIteratedLimit

/-! Actual successive soft-current boundary values with every retained color present. -/
noncomputable section
namespace Color.MultiSoftOrderedCurrent
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeSoftTheorem TreeSoftRecoil
open MultiSoftRecoil MultiSoftJointChannels MultiSoftPrefixes MultiSoftPrefixBoundary
open MultiSoftPrefixNormalization JointSoftRegularization Filter Topology
variable {m k : ℕ}

def referenceMomentum (q : Fin m → R4) (i : Fin (4+m)) : R4 :=
  Sum.elim momentum q (finSumFinEquiv.symm i)

def weight (q : Fin m → R4) (E : R4) (j : Fin m) (i : Fin (4+m)) : ℂ :=
  (dot (referenceMomentum q i) E / dot (referenceMomentum q i) (q j) : ℝ)

def currentAction (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) (hk : k<m)
    (F : (Fin (4+m) → ColorIndex) → ℂ) (c : Fin (4+m) → ColorIndex) : ℂ :=
  ∑ i : support m k,
    weight q (E ⟨k,hk⟩ (a (RealDirectionGeneric.softLabel m ⟨k,hk⟩))) ⟨k,hk⟩ i.val *
      ∑ b : ColorIndex, AdjointColor.adjointMatrix (c (RealDirectionGeneric.softLabel m ⟨k,hk⟩)) (c i.val) b *
        F (Function.update c i.val b)

def normalizedAmplitude (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) (c : Fin (4+m) → ColorIndex) (k : ℕ) (v : Fin k → ℝ) : ℂ :=
  (energyProduct v : ℂ)*prefixAmplitude q E a c k v

def normalizedBoundary (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) (c : Fin (4+m) → ColorIndex) (hk : k<m) (v : Fin k → ℝ) : ℂ :=
  -(energyProduct v : ℂ)*softAction (MultiSoftPrefixes.momenta q k v)
    (fun i => MultiSoftPrefixes.polarizations q E k v i (a i)) c (support m k) 0
    (c (RealDirectionGeneric.softLabel m ⟨k,hk⟩)) (q ⟨k,hk⟩)
    (E ⟨k,hk⟩ (a (RealDirectionGeneric.softLabel m ⟨k,hk⟩)))

theorem eventually_normalized_boundary (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) (c : Fin (4+m) → ColorIndex) (hk : k<m)
    (hq : MultiSoftChannelUnits.DirectionSeparation q) (hE : ∀ i b, dot (q i) (E i b)=0) :
    ∀ᶠ v in punctured k, Tendsto (fun u : ℝ => normalizedAmplitude q E a c (k+1) (Fin.snoc v u))
      (𝓝[≠] 0) (𝓝 (normalizedBoundary q E a c hk v)) := by
  filter_upwards [eventually_slice_soft_limit q E a c hk hq hE] with v hv
  have hh := tendsto_const_nhds.mul hv (a := (energyProduct v : ℂ))
  convert hh using 1
  · funext u
    simp only [normalizedAmplitude,energyProduct_snoc,Complex.ofReal_mul]
    ring
  · simp only [normalizedBoundary,mul_neg,neg_mul]

theorem weight_limit (q : Fin m → R4) (hq : MultiSoftChannelUnits.DirectionSeparation q)
    (E : R4) (hk : k<m) (i : Fin (4+m)) (hi : i ∈ support m k) :
    Tendsto (fun v : Parameter k =>
      (dot (MultiSoftPrefixes.momenta q k v i) E / dot (MultiSoftPrefixes.momenta q k v i) (q ⟨k,hk⟩) : ℝ))
      (punctured k) (𝓝 (dot (referenceMomentum q i) E / dot (referenceMomentum q i) (q ⟨k,hk⟩))) := by
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective i
  cases z with
  | inl h =>
    have hp := continuousAt_pi.mp (jointMomenta_continuousAt q) (Sum.inl h)
    have he : jointMomenta q 0 (Sum.inl h)=momentum h := by
      change MultiSoftRecoil.momenta q (ratioEnergy 0) (Sum.inl h)=momentum h
      rw [ratioEnergy_zero,seed_at_zero]
    have hd := (continuousAt_dot _ (fun _ => E) (0 : Parameter m) hp continuousAt_const).div
      (continuousAt_dot _ (fun _ => q ⟨k,hk⟩) (0 : Parameter m) hp continuousAt_const)
      (by simpa only [he] using hq.hard h ⟨k,hk⟩)
    have hh := hd.tendsto.comp (embed_tendsto (m:=m) (k:=k))
    have hh' := hh.mono_left (nhdsWithin_le_nhds (s := offAxes k))
    simpa only [MultiSoftPrefixes.momenta,TreeJointChannelBridge.actualMomenta,fullMomenta,
      Function.comp_apply,Function.comp_def,Pi.div_def,JointSoftRegularization.punctured,Equiv.symm_apply_apply,referenceMomentum,Sum.elim_inl,jointMomenta,Pi.div_apply,ratioEnergy_zero,seed_at_zero] using hh'
  | inr j =>
    have hj : j.val<k := by
      have h := (Finset.mem_filter.mp hi).2
      change 4+j.val<4+k at h
      omega
    have hneq : j ≠ (⟨k,hk⟩ : Fin m) := by
      intro h
      have hh := congrArg Fin.val h
      change j.val=k at hh
      omega
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with v hv
    simp only [MultiSoftPrefixes.momenta,TreeJointChannelBridge.actualMomenta,fullMomenta,
      Function.comp_apply,Equiv.symm_apply_apply,MultiSoftRecoil.momenta,
      referenceMomentum,Sum.elim_inr,dot_smul_left]
    have he : ratioEnergy (embed k v) j≠0 := by
      rw [ratioEnergy_embed v j hj]
      exact Finset.prod_ne_zero_iff.mpr (fun z _ => hv z)
    field_simp [he,hq.pair j ⟨k,hk⟩ hneq]

theorem normalizedBoundary_eq (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) (c : Fin (4+m) → ColorIndex) (hk : k<m) (v : Parameter k) :
    normalizedBoundary q E a c hk v=
      -(∑ i : support m k,
        (dot (MultiSoftPrefixes.momenta q k v i.val)
          (E ⟨k,hk⟩ (a (RealDirectionGeneric.softLabel m ⟨k,hk⟩))) /
          dot (MultiSoftPrefixes.momenta q k v i.val) (q ⟨k,hk⟩) : ℝ) *
        ∑ b : ColorIndex, AdjointColor.adjointMatrix
          (c (RealDirectionGeneric.softLabel m ⟨k,hk⟩)) (c i.val) b *
          normalizedAmplitude q E a (Function.update c i.val b) k v) := by
  simp only [normalizedBoundary,softAction,normalizedAmplitude,prefixAmplitude,Finset.mul_sum,neg_mul,Finset.sum_neg_distrib,Complex.ofReal_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem normalizedBoundary_limit (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) (c : Fin (4+m) → ColorIndex) (hk : k<m)
    (hq : MultiSoftChannelUnits.DirectionSeparation q)
    (F : (Fin (4+m) → ColorIndex) → ℂ)
    (hF : ∀ d, Tendsto (normalizedAmplitude q E a d k) (punctured k) (𝓝 (F d))) :
    Tendsto (normalizedBoundary q E a c hk) (punctured k) (𝓝 (-currentAction q E a hk F c)) := by
  have hh : Tendsto (fun v : Parameter k =>
      ∑ i : support m k,
        ((dot (MultiSoftPrefixes.momenta q k v i.val)
          (E ⟨k,hk⟩ (a (RealDirectionGeneric.softLabel m ⟨k,hk⟩))) /
          dot (MultiSoftPrefixes.momenta q k v i.val) (q ⟨k,hk⟩) : ℝ) : ℂ) *
        ∑ b : ColorIndex, AdjointColor.adjointMatrix
          (c (RealDirectionGeneric.softLabel m ⟨k,hk⟩)) (c i.val) b *
          normalizedAmplitude q E a (Function.update c i.val b) k v)
      (punctured k) (𝓝 (currentAction q E a hk F c)) := by
    apply tendsto_finsetSum
    intro i _
    apply Tendsto.mul
    · exact (Complex.continuous_ofReal.tendsto _).comp (weight_limit q hq _ hk i.val i.property)
    · apply tendsto_finsetSum
      intro b _
      exact tendsto_const_nhds.mul (hF (Function.update c i.val b))
  apply hh.neg.congr'
  exact Filter.Eventually.of_forall (fun v => (normalizedBoundary_eq q E a c hk v).symm)

theorem identify_next_limit (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) (c : Fin (4+m) → ColorIndex) (hk : k<m)
    (hq : MultiSoftChannelUnits.DirectionSeparation q) (hE : ∀ i b, dot (q i) (E i b)=0)
    (F : (Fin (4+m) → ColorIndex) → ℂ)
    (hF : ∀ d, Tendsto (normalizedAmplitude q E a d k) (punctured k) (𝓝 (F d)))
    (L : ℂ) (hL : Tendsto (normalizedAmplitude q E a c (k+1)) (punctured (k+1)) (𝓝 L)) :
    L = -currentAction q E a hk F c := by
  have hh := JointIteratedLimit.remove_last_limit (normalizedAmplitude q E a c (k+1))
    (normalizedBoundary q E a c hk) L hL (eventually_normalized_boundary q E a c hk hq hE)
  exact tendsto_nhds_unique hh (normalizedBoundary_limit q E a c hk hq F hF)

#print axioms eventually_normalized_boundary
#print axioms weight_limit
#print axioms normalizedBoundary_limit
#print axioms identify_next_limit
end Color.MultiSoftOrderedCurrent
