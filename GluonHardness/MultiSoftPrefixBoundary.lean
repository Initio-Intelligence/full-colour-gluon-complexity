import GluonHardness.MultiSoftPrefixKinematics
import GluonHardness.MultiSoftPrefixRegularity

/-! Actual one-step supported-amplitude soft boundaries on retained ratio prefixes. -/
noncomputable section
namespace Color.MultiSoftPrefixBoundary
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeSoftTheorem TreeSoftRecoil
open MultiSoftRecoil MultiSoftJointChannels MultiSoftPrefixes MultiSoftPrefixKinematics
open JointSoftRegularization Filter Topology
variable {m k : ℕ}

def prefixAmplitude (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) (c : Fin (4+m) → ColorIndex) (k : ℕ) (v : Fin k → ℝ) : ℂ :=
  TreeRootIndependence.supportedAmplitude (MultiSoftPrefixes.momenta q k v)
    (fun i => MultiSoftPrefixes.polarizations q E k v i (a i)) c (support m k) 0

theorem zero_mem_support : (0 : Fin (4+m)) ∈ support m k := by
  simp [support]

theorem sliceAmplitude_eq (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) (c : Fin (4+m) → ColorIndex) (hk : k<m)
    (v : Fin k → ℝ) (u : ℝ) :
    prefixAmplitude q E a c (k+1) (Fin.snoc v u)=
      softRootAmplitude (sliceMomenta q v u) (slicePolarizations q E a v u) c
        (support m k) (c (RealDirectionGeneric.softLabel m ⟨k,hk⟩))
        (E ⟨k,hk⟩ (a (RealDirectionGeneric.softLabel m ⟨k,hk⟩))) := by
  unfold prefixAmplitude
  rw [TreeRootIndependence.supported_amplitude_root_independent _ _ _ _ 0
    (RealDirectionGeneric.softLabel m ⟨k,hk⟩) zero_mem_support
    (by rw [support_succ hk]; exact Finset.mem_insert_self _ _)
    (conservation_on_support q (Fin.snoc v u))]
  unfold TreeRootIndependence.supportedAmplitude softRootAmplitude
  rw [support_succ hk,Finset.erase_insert (newest_not_mem hk),
    Finset.card_insert_of_notMem (newest_not_mem hk)]
  dsimp only
  rw [newest_polarization]
  have hc : (support m k).card+1-3=(support m k).card-2 := by omega
  rw [hc]
  rfl

theorem softAction_scale_direction {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (S : Finset (Fin n)) (r : Fin n) (b : ColorIndex) (q E : R4) (g : ℝ) (hg : g≠0) :
    (g : ℂ)*softAction p ε c S r b (g • q) E=softAction p ε c S r b q E := by
  unfold softAction
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [dot_smul_right]
  have he : g*(dot (p i.val) E / (g*dot (p i.val) q))=
      dot (p i.val) E / dot (p i.val) q := by
    by_cases hd : dot (p i.val) q=0
    · simp [hd]
    · field_simp [hg,hd]
  rw [← mul_assoc]
  have hc : (g : ℂ)*(dot (p i.val) E / (g*dot (p i.val) q) : ℂ)=
      (dot (p i.val) E / dot (p i.val) q : ℂ) := by exact_mod_cast he
  simpa only [Complex.ofReal_mul] using congrArg
    (fun z : ℂ => z * ∑ d : ColorIndex, AdjointColor.adjointMatrix b (c i.val) d *
      TreeRootIndependence.supportedAmplitude p ε (Function.update c i.val d) S r) hc

theorem slice_soft_limit (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) (c : Fin (4+m) → ColorIndex) (hk : k<m)
    (v : Fin k → ℝ) (hv : v ∈ offAxes k)
    (hq : ∀ i, dot (q i) (q i)=0) (hE : ∀ i b, dot (q i) (E i b)=0)
    (hn : dot (totalOutgoing q (ratioEnergy (embed k v))) ell ≠ 0)
    (hR : HardChannelsRegular (MultiSoftPrefixes.momenta q k v) (support m k))
    (hpq : ∀ i ∈ support m k, dot (MultiSoftPrefixes.momenta q k v i) (q ⟨k,hk⟩)≠0) :
    Tendsto (fun u : ℝ => (((∏ j, v j)*u : ℝ) : ℂ)*prefixAmplitude q E a c (k+1) (Fin.snoc v u))
      (𝓝[≠] 0)
      (𝓝 (-softAction (MultiSoftPrefixes.momenta q k v)
        (fun i => MultiSoftPrefixes.polarizations q E k v i (a i)) c (support m k) 0
        (c (RealDirectionGeneric.softLabel m ⟨k,hk⟩)) (q ⟨k,hk⟩)
        (E ⟨k,hk⟩ (a (RealDirectionGeneric.softLabel m ⟨k,hk⟩))))) := by
  have hg : (∏ j, v j)≠0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hv j)
  have hS : 3 ≤ (support m k).card := by rw [support_card (by omega)]; omega
  have hp0 : sliceMomenta q v 0=MultiSoftPrefixes.momenta q k v := momenta_snoc_zero q v
  have he0 : slicePolarizations q E a v 0=(fun i => MultiSoftPrefixes.polarizations q E k v i (a i)) := by
    funext i
    exact congrFun (congrFun (polarizations_snoc_zero q E v) i) (a i)
  have hl := soft_root_amplitude_limit (sliceMomenta q v) (slicePolarizations q E a v)
    c (support m k) hS 0 zero_mem_support (c (RealDirectionGeneric.softLabel m ⟨k,hk⟩))
    ((∏ j, v j) • q ⟨k,hk⟩) (E ⟨k,hk⟩ (a (RealDirectionGeneric.softLabel m ⟨k,hk⟩)))
    (sliceMomenta_continuousAt q v hn) (slicePolarizations_continuousAt q E a v hn)
    (by rw [dot_smul_left,dot_smul_right,hq]; ring)
    (by rwa [hp0])
    (by intro i hi; rw [hp0,dot_smul_right]; exact mul_ne_zero hg (hpq i hi))
    (slice_recoilData q E a hk v hq hE hn)
  have hh := tendsto_const_nhds.mul hl (a := ((∏ j, v j : ℝ) : ℂ))
  rw [hp0,he0,mul_neg,softAction_scale_direction _ _ _ _ _ _ _ _ _ hg] at hh
  apply hh.congr'
  exact Filter.Eventually.of_forall (fun u => by dsimp only; rw [sliceAmplitude_eq q E a c hk v u]; push_cast; ring)

theorem embed_tendsto : Tendsto (embed (m:=m) k) (𝓝 (0 : Parameter k)) (𝓝 0) := by
  simpa only [embed_zero] using ((embed_continuous (m:=m) k).continuousAt (x := (0 : Parameter k))).tendsto

theorem prefix_denom_nonzero (q : Fin m → R4) :
    ∀ᶠ v in punctured k, dot (totalOutgoing q (ratioEnergy (embed k v))) ell≠0 :=
  (embed_tendsto.eventually (denominator_nonzero q)).filter_mono nhdsWithin_le_nhds

theorem hard_pairing_nonzero (q : Fin m → R4) (hq : MultiSoftChannelUnits.DirectionSeparation q)
    (h : Fin 4) (j : Fin m) :
    ∀ᶠ v in punctured k, dot (MultiSoftPrefixes.momenta q k v (RealDirectionGeneric.hardLabel m h)) (q j)≠0 := by
  have hp := (continuousAt_pi.mp (jointMomenta_continuousAt q) (Sum.inl h))
  have hd := continuousAt_dot _ (fun _ => q j) (0 : Parameter m) hp continuousAt_const
  have hn := hd.eventually_ne (by
    change dot (MultiSoftRecoil.momenta q (ratioEnergy 0) (Sum.inl h)) (q j)≠0
    rw [ratioEnergy_zero,seed_at_zero]
    exact hq.hard h j)
  have hh := (embed_tendsto (k:=k).eventually hn).filter_mono (nhdsWithin_le_nhds (s := offAxes k))
  simpa only [MultiSoftPrefixes.momenta,TreeJointChannelBridge.actualMomenta,fullMomenta,
    Function.comp_apply,RealDirectionGeneric.hardLabel,Equiv.symm_apply_apply,jointMomenta,JointSoftRegularization.punctured] using hh

theorem prefix_pairings_nonzero (q : Fin m → R4) (hq : MultiSoftChannelUnits.DirectionSeparation q)
    (hk : k<m) :
    ∀ᶠ v in punctured k, ∀ i ∈ support m k,
      dot (MultiSoftPrefixes.momenta q k v i) (q ⟨k,hk⟩)≠0 := by
  have hh := Filter.eventually_all.mpr (fun h : Fin 4 => hard_pairing_nonzero (k:=k) q hq h ⟨k,hk⟩)
  filter_upwards [hh,self_mem_nhdsWithin] with v hv haxes
  intro i hi
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective i
  cases z with
  | inl h => exact hv h
  | inr j =>
    have hj : j.val<k := by
      have h := (Finset.mem_filter.mp hi).2
      change 4+j.val<4+k at h
      omega
    simp only [MultiSoftPrefixes.momenta,TreeJointChannelBridge.actualMomenta,fullMomenta,
      Function.comp_apply,Equiv.symm_apply_apply,MultiSoftRecoil.momenta]
    rw [ratioEnergy_embed v j hj,dot_smul_left]
    apply mul_ne_zero
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ => haxes i)
    · exact hq.pair j ⟨k,hk⟩ (by intro he; have hh := congrArg Fin.val he; change j.val=k at hh; omega)

theorem eventually_slice_soft_limit (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) (c : Fin (4+m) → ColorIndex) (hk : k<m)
    (hq : MultiSoftChannelUnits.DirectionSeparation q) (hE : ∀ i b, dot (q i) (E i b)=0) :
    ∀ᶠ v in punctured k,
    Tendsto (fun u : ℝ => (((∏ j, v j)*u : ℝ) : ℂ)*prefixAmplitude q E a c (k+1) (Fin.snoc v u))
      (𝓝[≠] 0)
      (𝓝 (-softAction (MultiSoftPrefixes.momenta q k v)
        (fun i => MultiSoftPrefixes.polarizations q E k v i (a i)) c (support m k) 0
        (c (RealDirectionGeneric.softLabel m ⟨k,hk⟩)) (q ⟨k,hk⟩)
        (E ⟨k,hk⟩ (a (RealDirectionGeneric.softLabel m ⟨k,hk⟩))))) := by
  filter_upwards [prefix_denom_nonzero (k:=k) q,
    prefix_pairings_nonzero q hq hk,
    MultiSoftPrefixRegularity.hardChannelsRegular q hq (show k≤m by omega),
    self_mem_nhdsWithin] with v hn hpq hR hv
  exact slice_soft_limit q E a c hk v hv hq.null hE hn hR hpq

#print axioms sliceAmplitude_eq
#print axioms softAction_scale_direction
#print axioms slice_soft_limit
#print axioms eventually_slice_soft_limit
end Color.MultiSoftPrefixBoundary
