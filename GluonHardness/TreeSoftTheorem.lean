import GluonHardness.TreeSoftLimit
import GluonHardness.TreeSoftPartitions
import GluonHardness.TreeCurrentSupport
import GluonHardness.TreeRootIndependence

/-! The leading soft limit of the actual finite color-dressed tree sum. -/
noncomputable section
namespace Color.TreeSoftTheorem
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeCurrentRecursion
open TreeWardInduction TreeWardTheorem TreeCurrentContinuity TreeSoftLimit TreeSoftPartitions
open Filter Topology

/-- Generic hard channels exclude singleton complements, which become soft poles. -/
def HardChannelsRegular {n : ℕ} (p : Fin n → R4) (S : Finset (Fin n)) : Prop :=
  ∀ A ⊆ S, 2 ≤ A.card → A.card ≤ S.card-2 →
    dot (subsetMomentum p A) (subsetMomentum p A) ≠ 0

def RecoilData {n : ℕ} (p ε : ℝ → Fin n → R4) (S : Finset (Fin n)) (q : R4) (t : ℝ) : Prop :=
  subsetMomentum (p t) S = -(t • q) ∧
    ∀ i ∈ S, dot (p t i) (p t i) = 0 ∧ dot (p t i) (ε t i) = 0

theorem complement_regular {n : ℕ} (p : Fin n → R4) (S : Finset (Fin n))
    (hS : 3 ≤ S.card) (hR : HardChannelsRegular p S) (i : S) :
    InternalChannelsRegular p (S.erase i.val) := by
  intro A hA h2 hlt
  apply hR A (hA.trans (Finset.erase_subset _ _)) h2
  have hc := singleton_complement_card S i
  omega

theorem complement_momentum {n : ℕ} (p : Fin n → R4) (S : Finset (Fin n))
    (i : S) (q : R4) (t : ℝ) (hc : subsetMomentum p S = -(t • q)) :
    subsetMomentum p (S.erase i.val) = -(p i.val+t • q) := by
  have hs := Finset.sum_erase_add (s := S) p i.property
  change subsetMomentum p (S.erase i.val)+p i.val = subsetMomentum p S at hs
  rw [hc] at hs
  calc
    _ = -(t • q)-p i.val := (eq_sub_iff_add_eq).mpr hs
    _ = _ := by abel

def externalTerm {n : ℕ} (p ε : Fin n → R4) (colors : Fin n → ColorIndex)
    (S : Finset (Fin n)) (i : S) (a : ColorIndex) : R4 :=
  joinTwo (subsetMomentum p {i.val}) (subsetMomentum p (S.erase i.val))
    (summedCurrent p ε colors {i.val}) (summedCurrent p ε colors (S.erase i.val)) a

theorem externalTerm_scaled {n : ℕ} (p ε : Fin n → R4) (colors : Fin n → ColorIndex)
    (S : Finset (Fin n)) (hS : 3 ≤ S.card) (i : S) (a : ColorIndex) (q E : R4) (t : ℝ)
    (hc : subsetMomentum p S = -(t • q)) :
    t*dot E (externalTerm p ε colors S i a) =
      ∑ b : ColorIndex, t*dot E (cubicVertex a (colors i.val) b (p i.val)
        (-(p i.val+t • q)) (ε i.val)
        ((dot (p i.val+t • q) (p i.val+t • q))⁻¹ •
          amputatedCurrent p ε colors (S.erase i.val) b)) := by
  have hcard : 2 ≤ (S.erase i.val).card := by
    rw [singleton_complement_card S i]
    omega
  have hm := complement_momentum p S i q t hc
  have hn (P : R4) : dot (-P) (-P) = dot P P := by
    simp only [dot,Pi.neg_apply]
    ring
  unfold externalTerm
  rw [summedCurrent_singleton,summedCurrent_eq p ε colors hcard,hm,hn]
  simp only [subsetMomentum,Finset.sum_singleton]
  rw [joinTwo_leaf_left,dot_sum_right,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rfl

theorem externalTerm_limit {n : ℕ} (p ε : ℝ → Fin n → R4) (colors : Fin n → ColorIndex)
    (S : Finset (Fin n)) (hS : 3 ≤ S.card) (i : S) (a : ColorIndex) (q E : R4)
    (hp : ContinuousAt p 0) (hε : ContinuousAt ε 0) (hq : dot q q = 0)
    (hR : HardChannelsRegular (p 0) S) (hpq : dot (p 0 i.val) q ≠ 0)
    (hdata : ∀ᶠ t in 𝓝 (0 : ℝ), RecoilData p ε S q t) :
    Tendsto (fun t => t*dot E (externalTerm (p t) (ε t) colors S i a)) (𝓝[≠] 0)
      (𝓝 (∑ b : ColorIndex, structureConstant a (colors i.val) b *
        (dot (p 0 i.val) E / dot (p 0 i.val) q *
          dot (ε 0 i.val) (amputatedCurrent (p 0) (ε 0) colors (S.erase i.val) b)))) := by
  have hlim (b : ColorIndex) := actual_current_vertex_limit p ε colors (S.erase i.val)
    a (colors i.val) b (fun t => p t i.val) (fun t => ε t i.val) q E hp hε
    (continuousAt_pi.mp hp i.val) (continuousAt_pi.mp hε i.val) hq hpq
    (complement_regular (p 0) S hS hR i)
    (hdata.mono (fun t ht => ⟨fun j hj => ht.2 j (Finset.mem_of_mem_erase hj),
      complement_momentum (p t) S i q t ht.1,ht.2 i.val i.property⟩))
  have hsum := tendsto_finsetSum Finset.univ (fun b _ => hlim b)
  apply Tendsto.congr' _ hsum
  filter_upwards [hdata.filter_mono nhdsWithin_le_nhds] with t ht
  exact (externalTerm_scaled (p t) (ε t) colors S hS i a q E t ht.1).symm

theorem small_current_continuous {n : ℕ} (p ε : ℝ → Fin n → R4) (colors : Fin n → ColorIndex)
    (S A : Finset (Fin n)) (hAS : A ⊆ S) (hA : A.card ≤ S.card-2)
    (hp : ContinuousAt p 0) (hε : ContinuousAt ε 0) (hR : HardChannelsRegular (p 0) S) :
    ContinuousAt (fun t => summedCurrent (p t) (ε t) colors A) 0 := by
  apply summedCurrent_continuousAt p ε colors 0 hp hε A
  intro B hBA hB
  exact hR B (hBA.trans hAS) hB ((Finset.card_le_card hBA).trans hA)

theorem scaled_continuous_zero (f : ℝ → ℝ) (hf : ContinuousAt f 0) :
    Tendsto (fun t => t*f t) (𝓝[≠] 0) (𝓝 0) := by
  simpa only [Pi.mul_def,id_eq,zero_mul] using (continuousAt_id.mul hf).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)

def regularCubic {n : ℕ} (p ε : Fin n → R4) (colors : Fin n → ColorIndex)
    (S : Finset (Fin n)) (a : ColorIndex) : R4 :=
  ∑ P : {P : BinaryPartition S // RegularBinary P},
    joinTwo (subsetMomentum p P.val.val.1) (subsetMomentum p P.val.val.2)
      (summedCurrent p ε colors P.val.val.1) (summedCurrent p ε colors P.val.val.2) a

def quarticRoot {n : ℕ} (p ε : Fin n → R4) (colors : Fin n → ColorIndex)
    (S : Finset (Fin n)) (a : ColorIndex) : R4 :=
  ∑ P : TernaryPartition S,
    joinThree (summedCurrent p ε colors P.val.1.1) (summedCurrent p ε colors P.val.1.2)
      (summedCurrent p ε colors P.val.2) a

theorem amputated_root_decomposition {n : ℕ} (p ε : Fin n → R4) (colors : Fin n → ColorIndex)
    (S : Finset (Fin n)) (hS : 3 ≤ S.card) (a : ColorIndex) :
    amputatedCurrent p ε colors S a =
      (∑ i : S, externalTerm p ε colors S i a)+regularCubic p ε colors S a+quarticRoot p ε colors S a := by
  rw [current_recursion_nonleaf p ε colors (by omega),
    sum_joinTwo_singleton_regular S hS (subsetMomentum p) (summedCurrent p ε colors)]
  simp only [Pi.add_apply,Finset.sum_apply,externalTerm,regularCubic,quarticRoot]

theorem regularCubic_continuous {n : ℕ} (p ε : ℝ → Fin n → R4)
    (colors : Fin n → ColorIndex) (S : Finset (Fin n)) (a : ColorIndex)
    (hp : ContinuousAt p 0) (hε : ContinuousAt ε 0) (hR : HardChannelsRegular (p 0) S) :
    ContinuousAt (fun t => regularCubic (p t) (ε t) colors S a) 0 := by
  apply continuousAt_sum
  intro P _
  have hsub := binary_subsets P.val
  have hb := regular_binary_bounds P.val P.property
  have hJ := continuousAt_joinTwo _ _ _ _ 0
    (continuousAt_subsetMomentum p 0 hp P.val.val.1)
    (continuousAt_subsetMomentum p 0 hp P.val.val.2)
    (small_current_continuous p ε colors S _ hsub.1 hb.2.1 hp hε hR)
    (small_current_continuous p ε colors S _ hsub.2 hb.2.2.2 hp hε hR)
  exact continuousAt_pi.mp hJ a

theorem quarticRoot_continuous {n : ℕ} (p ε : ℝ → Fin n → R4)
    (colors : Fin n → ColorIndex) (S : Finset (Fin n)) (a : ColorIndex)
    (hp : ContinuousAt p 0) (hε : ContinuousAt ε 0) (hR : HardChannelsRegular (p 0) S) :
    ContinuousAt (fun t => quarticRoot (p t) (ε t) colors S a) 0 := by
  apply continuousAt_sum
  intro P _
  have hsub := ternary_subsets P
  have hb := ternary_block_bounds P
  have hJ := continuousAt_joinThree _ _ _ 0
    (small_current_continuous p ε colors S _ hsub.1 hb.1 hp hε hR)
    (small_current_continuous p ε colors S _ hsub.2.1 hb.2.1 hp hε hR)
    (small_current_continuous p ε colors S _ hsub.2.2 hb.2.2 hp hε hR)
  exact continuousAt_pi.mp hJ a

/-- The leading soft limit of the entire actual amputated root current. Every
singleton channel is included once, and all other root terms vanish after scaling. -/
theorem soft_root_source_limit {n : ℕ} (p ε : ℝ → Fin n → R4)
    (colors : Fin n → ColorIndex) (S : Finset (Fin n)) (hS : 3 ≤ S.card)
    (a : ColorIndex) (q E : R4) (hp : ContinuousAt p 0) (hε : ContinuousAt ε 0)
    (hq : dot q q = 0) (hR : HardChannelsRegular (p 0) S)
    (hpq : ∀ i ∈ S, dot (p 0 i) q ≠ 0)
    (hdata : ∀ᶠ t in 𝓝 (0 : ℝ), RecoilData p ε S q t) :
    Tendsto (fun t => t*dot E (amputatedCurrent (p t) (ε t) colors S a)) (𝓝[≠] 0)
      (𝓝 (∑ i : S, ∑ b : ColorIndex, structureConstant a (colors i.val) b *
        (dot (p 0 i.val) E / dot (p 0 i.val) q *
          dot (ε 0 i.val) (amputatedCurrent (p 0) (ε 0) colors (S.erase i.val) b)))) := by
  have hsing := tendsto_finsetSum Finset.univ (fun i _ =>
    externalTerm_limit p ε colors S hS i a q E hp hε hq hR (hpq i.val i.property) hdata)
  have hreg := scaled_continuous_zero
    (fun t => dot E (regularCubic (p t) (ε t) colors S a))
    (continuousAt_dot _ _ 0 continuousAt_const (regularCubic_continuous p ε colors S a hp hε hR))
  have hquart := scaled_continuous_zero
    (fun t => dot E (quarticRoot (p t) (ε t) colors S a))
    (continuousAt_dot _ _ 0 continuousAt_const (quarticRoot_continuous p ε colors S a hp hε hR))
  have htotal := (hsing.add hreg).add hquart
  simp only [add_zero] at htotal
  apply Tendsto.congr' _ htotal
  exact Filter.Eventually.of_forall (fun t => by
    dsimp only
    rw [amputated_root_decomposition (p t) (ε t) colors S hS a]
    simp only [dot_add_right,dot_sum_right,mul_add,Finset.mul_sum])

/-- An external soft root attached to a hard support S, with the literal Feynman phase. -/
def softRootAmplitude {n : ℕ} (p ε : Fin n → R4) (colors : Fin n → ColorIndex)
    (S : Finset (Fin n)) (a : ColorIndex) (E : R4) : ℂ :=
  -(Complex.I^(S.card-2)) * (dot E (amputatedCurrent p ε colors S a) : ℂ)

/-- Actual adjoint color-charge action on one fixed supported hard amplitude. -/
def softAction {n : ℕ} (p ε : Fin n → R4) (colors : Fin n → ColorIndex)
    (S : Finset (Fin n)) (root : Fin n) (a : ColorIndex) (q E : R4) : ℂ :=
  ∑ i : S, (dot (p i.val) E / dot (p i.val) q : ℂ) *
    ∑ b : ColorIndex, AdjointColor.adjointMatrix a (colors i.val) b *
      TreeRootIndependence.supportedAmplitude p ε (Function.update colors i.val b) S root

theorem supportedAmplitude_update {n : ℕ} (p ε : Fin n → R4) (colors : Fin n → ColorIndex)
    (S : Finset (Fin n)) (i : Fin n) (b : ColorIndex) :
    TreeRootIndependence.supportedAmplitude p ε (Function.update colors i b) S i =
      -(Complex.I^(S.card-3)) *
        (dot (ε i) (amputatedCurrent p ε colors (S.erase i) b) : ℂ) := by
  unfold TreeRootIndependence.supportedAmplitude
  rw [Function.update_self,TreeCurrentSupport.amputatedCurrent_update_outside p ε colors
    (S.erase i) i b (by simp)]

theorem leading_coefficient_eq {n : ℕ} (p ε : Fin n → R4) (colors : Fin n → ColorIndex)
    (S : Finset (Fin n)) (hS : 3 ≤ S.card) (root : Fin n) (hroot : root ∈ S)
    (a : ColorIndex) (q E : R4) (hcons : (∑ i ∈ S, p i) = 0) :
    -(Complex.I^(S.card-2)) *
      ((∑ i : S, ∑ b : ColorIndex, structureConstant a (colors i.val) b *
        (dot (p i.val) E / dot (p i.val) q *
          dot (ε i.val) (amputatedCurrent p ε colors (S.erase i.val) b)) : ℝ) : ℂ) =
      -softAction p ε colors S root a q E := by
  unfold softAction
  simp only [Complex.ofReal_sum,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro b _
  rw [TreeRootIndependence.supported_amplitude_root_independent p ε
    (Function.update colors i.val b) S root i.val hroot i.property hcons,
    supportedAmplitude_update]
  have he : S.card-2 = (S.card+1)-3 := by omega
  rw [he]
  have hphase := TreeSoftLocal.soft_phase_adjoint S.card hS a (colors i.val) b
    (dot (p i.val) E / dot (p i.val) q)
    (dot (ε i.val) (amputatedCurrent p ε colors (S.erase i.val) b))
  push_cast
  push_cast at hphase
  linear_combination hphase

/-- General leading single-soft theorem for the actual supported tree amplitude.
The limit is minus the actual adjoint soft current in these phase conventions. -/
theorem soft_root_amplitude_limit {n : ℕ} (p ε : ℝ → Fin n → R4)
    (colors : Fin n → ColorIndex) (S : Finset (Fin n)) (hS : 3 ≤ S.card)
    (root : Fin n) (hroot : root ∈ S) (a : ColorIndex) (q E : R4)
    (hp : ContinuousAt p 0) (hε : ContinuousAt ε 0)
    (hq : dot q q = 0) (hR : HardChannelsRegular (p 0) S)
    (hpq : ∀ i ∈ S, dot (p 0 i) q ≠ 0)
    (hdata : ∀ᶠ t in 𝓝 (0 : ℝ), RecoilData p ε S q t) :
    Tendsto (fun t : ℝ => (t : ℂ)*softRootAmplitude (p t) (ε t) colors S a E) (𝓝[≠] 0)
      (𝓝 (-softAction (p 0) (ε 0) colors S root a q E)) := by
  have hreal := soft_root_source_limit p ε colors S hS a q E hp hε hq hR hpq hdata
  have hcomplex := (Complex.continuous_ofReal.tendsto _).comp hreal
  have hd0 := hdata.self_of_nhds
  have hc : (∑ i ∈ S, p 0 i) = 0 := by
    simpa only [RecoilData,subsetMomentum,zero_smul,neg_zero] using hd0.1
  have hlim : Tendsto (fun t : ℝ => -(Complex.I^(S.card-2)) *
      ((t*dot E (amputatedCurrent (p t) (ε t) colors S a) : ℝ) : ℂ)) (𝓝[≠] 0)
      (𝓝 (-softAction (p 0) (ε 0) colors S root a q E)) := by
    rw [← leading_coefficient_eq (p 0) (ε 0) colors S hS root hroot a q E hc]
    exact tendsto_const_nhds.mul hcomplex
  apply Tendsto.congr' _ hlim
  exact Filter.Eventually.of_forall (fun t => by
    dsimp only
    unfold softRootAmplitude
    push_cast
    ring)

/-- The same limit for the original full-universe amplitude definition, with an
actual soft external leg and all hard legs in its complement. -/
theorem amplitude_soft_limit {n : ℕ} (p ε : ℝ → Fin n → R4)
    (colors : Fin n → ColorIndex) (soft root : Fin n)
    (hS : 3 ≤ (Finset.univ.erase soft).card) (hroot : root ∈ Finset.univ.erase soft)
    (q E : R4) (hp : ContinuousAt p 0) (hε : ContinuousAt ε 0)
    (hq : dot q q = 0) (hR : HardChannelsRegular (p 0) (Finset.univ.erase soft))
    (hpq : ∀ i ∈ Finset.univ.erase soft, dot (p 0 i) q ≠ 0)
    (hdata : ∀ᶠ t in 𝓝 (0 : ℝ), p t soft = t • q ∧ ε t soft = E ∧
      RecoilData p ε (Finset.univ.erase soft) q t) :
    Tendsto (fun t : ℝ => (t : ℂ)*amplitude (p t) (ε t) colors soft) (𝓝[≠] 0)
      (𝓝 (-softAction (p 0) (ε 0) colors (Finset.univ.erase soft) root (colors soft) q E)) := by
  have hlim := soft_root_amplitude_limit p ε colors (Finset.univ.erase soft) hS root hroot
    (colors soft) q E hp hε hq hR hpq (hdata.mono (fun _ h => h.2.2))
  apply Tendsto.congr' _ hlim
  have hc : (Finset.univ.erase soft).card = n-1 := by simp
  have he : (Finset.univ.erase soft).card-2 = n-3 := by omega
  filter_upwards [hdata.filter_mono nhdsWithin_le_nhds] with t ht
  rw [softRootAmplitude,amplitude,ht.2.1,he]

/-- The common amplitude sign cancels in the actual color-density entry. -/
theorem amplitude_soft_density_limit {n : ℕ} (p ε : ℝ → Fin n → R4)
    (colors other : Fin n → ColorIndex) (soft root : Fin n)
    (hS : 3 ≤ (Finset.univ.erase soft).card) (hroot : root ∈ Finset.univ.erase soft)
    (q E : R4) (hp : ContinuousAt p 0) (hε : ContinuousAt ε 0)
    (hq : dot q q = 0) (hR : HardChannelsRegular (p 0) (Finset.univ.erase soft))
    (hpq : ∀ i ∈ Finset.univ.erase soft, dot (p 0 i) q ≠ 0)
    (hdata : ∀ᶠ t in 𝓝 (0 : ℝ), p t soft = t • q ∧ ε t soft = E ∧
      RecoilData p ε (Finset.univ.erase soft) q t) :
    Tendsto (fun t : ℝ => (t : ℂ)^2 * amplitude (p t) (ε t) colors soft *
      star (amplitude (p t) (ε t) other soft)) (𝓝[≠] 0)
      (𝓝 (softAction (p 0) (ε 0) colors (Finset.univ.erase soft) root (colors soft) q E *
        star (softAction (p 0) (ε 0) other (Finset.univ.erase soft) root (other soft) q E))) := by
  have h1 := amplitude_soft_limit p ε colors soft root hS hroot q E hp hε hq hR hpq hdata
  have h2 := amplitude_soft_limit p ε other soft root hS hroot q E hp hε hq hR hpq hdata
  have h := h1.mul h2.star
  simp only [star_neg,neg_mul_neg] at h
  apply Tendsto.congr' _ h
  exact Filter.Eventually.of_forall (fun t => by
    dsimp only
    simp only [star_mul',Complex.star_def,Complex.conj_ofReal]
    ring)

#print axioms amplitude_soft_limit
#print axioms amplitude_soft_density_limit
#print axioms leading_coefficient_eq
#print axioms soft_root_amplitude_limit
#print axioms amputated_root_decomposition
#print axioms soft_root_source_limit
#print axioms externalTerm_limit
end Color.TreeSoftTheorem
