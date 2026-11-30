import GluonHardness.TreeRootIndependence
import GluonHardness.TreeWardTheorem
import GluonHardness.TreeSoftRecoil
import GluonHardness.TreeRecoilFamily

/-! Exact polarization linearity and external gauge shifts of the actual amplitude. -/
noncomputable section
namespace Color.TreeGaugeShift
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeCurrentRecursion
open TreeWardTheorem TreeWardInduction TreeRootIndependence

theorem tree_current_congr {n : ℕ} (p ε η : Fin n → R4) (c : Fin n → ColorIndex)
    (T : Tree n) (h : ∀ k ∈ T.leaves, ε k = η k) : T.current p ε c = T.current p η c := by
  induction T with
  | leaf i => simp only [Tree.current, h i (by simp [Tree.leaves])]
  | cubic T U hT hU =>
    have ht := hT (fun k hk => h k (by simp [Tree.leaves,hk]))
    have hu := hU (fun k hk => h k (by simp [Tree.leaves,hk]))
    simp only [Tree.current,ht,hu]
  | quartic T U V hT hU hV =>
    have ht := hT (fun k hk => h k (by simp [Tree.leaves,hk]))
    have hu := hU (fun k hk => h k (by simp [Tree.leaves,hk]))
    have hv := hV (fun k hk => h k (by simp [Tree.leaves,hk]))
    simp only [Tree.current,ht,hu,hv]

theorem tree_amputated_congr {n : ℕ} (p ε η : Fin n → R4) (c : Fin n → ColorIndex)
    (T : Tree n) (h : ∀ k ∈ T.leaves, ε k = η k) : T.amputated p ε c = T.amputated p η c := by
  cases T with
  | leaf i => simp only [Tree.amputated, h i (by simp [Tree.leaves])]
  | cubic T U =>
    have ht := tree_current_congr p ε η c T (fun k hk => h k (by simp [Tree.leaves,hk]))
    have hu := tree_current_congr p ε η c U (fun k hk => h k (by simp [Tree.leaves,hk]))
    simp only [Tree.amputated,ht,hu]
  | quartic T U V =>
    have ht := tree_current_congr p ε η c T (fun k hk => h k (by simp [Tree.leaves,hk]))
    have hu := tree_current_congr p ε η c U (fun k hk => h k (by simp [Tree.leaves,hk]))
    have hv := tree_current_congr p ε η c V (fun k hk => h k (by simp [Tree.leaves,hk]))
    simp only [Tree.amputated,ht,hu,hv]

theorem amputatedCurrent_congr {n : ℕ} (p ε η : Fin n → R4) (c : Fin n → ColorIndex)
    (S : Finset (Fin n)) (h : ∀ k ∈ S, ε k = η k) :
    amputatedCurrent p ε c S = amputatedCurrent p η c S := by
  unfold amputatedCurrent
  apply Finset.sum_congr rfl
  intro T hT
  apply tree_amputated_congr
  intro k hk
  exact h k (by rw [← ((mem_diagrams S T).mp hT).2.2]; exact List.mem_toFinset.mpr hk)

theorem amputatedCurrent_update_outside {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) (B : R4) :
    amputatedCurrent p (Function.update ε i B) c S = amputatedCurrent p ε c S := by
  apply amputatedCurrent_congr
  intro k hk
  have hki : k ≠ i := by intro he; subst k; exact hi hk
  exact Function.update_of_ne hki _ _

/-- Root polarization linearity follows from independence of the amputated current. -/
theorem supported_root_linear {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (S : Finset (Fin n)) (root : Fin n) (B C : R4) (r : ℝ) :
    supportedAmplitude p (Function.update ε root (B+r • C)) c S root =
      supportedAmplitude p (Function.update ε root B) c S root +
      (r : ℂ) * supportedAmplitude p (Function.update ε root C) c S root := by
  simp only [supportedAmplitude,Function.update_self,
    amputatedCurrent_update_outside p ε c (S.erase root) root (Finset.notMem_erase _ _),
    TreeSoftRecoil.dot_add_left,TreeWardInduction.dot_smul_left,
    Complex.ofReal_add,Complex.ofReal_mul]
  ring

/-- Actual linearity in any external leg, using the proved rerooting theorem. -/
theorem supported_leg_linear {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (S : Finset (Fin n)) (root i : Fin n) (hroot : root ∈ S) (hi : i ∈ S)
    (hcons : (∑ k ∈ S, p k) = 0) (B C : R4) (r : ℝ) :
    supportedAmplitude p (Function.update ε i (B+r • C)) c S root =
      supportedAmplitude p (Function.update ε i B) c S root +
      (r : ℂ) * supportedAmplitude p (Function.update ε i C) c S root := by
  rw [supported_amplitude_root_independent p _ c S root i hroot hi hcons,
    supported_amplitude_root_independent p (Function.update ε i B) c S root i hroot hi hcons,
    supported_amplitude_root_independent p (Function.update ε i C) c S root i hroot hi hcons]
  exact supported_root_linear p ε c S i B C r

theorem supported_ward {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S)
    (hcons : (∑ k ∈ S, p k) = 0) (hp : ∀ k ∈ S, dot (p k) (p k) = 0)
    (hε : ∀ k ∈ S, k ≠ i → dot (p k) (ε k) = 0)
    (hP : InternalChannelsRegular p (S.erase i)) :
    supportedAmplitude p (Function.update ε i (p i)) c S i = 0 := by
  have hw := (currents_transverse p ε c (S.erase i)
    (fun k hk => hp k (Finset.mem_of_mem_erase hk))
    (fun k hk => hε k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)) hP).1 (c i)
  have hs : subsetMomentum p (S.erase i) = -p i := by
    have hh := Finset.sum_erase_add (s := S) p hi
    rw [hcons] at hh
    exact eq_neg_of_add_eq_zero_left hh
  rw [hs] at hw
  have hd : dot (p i) (amputatedCurrent p ε c (S.erase i) (c i)) = 0 := by
    simp only [dot,Pi.neg_apply] at hw ⊢
    linear_combination -hw
  simp only [supportedAmplitude,Function.update_self,
    amputatedCurrent_update_outside p ε c (S.erase i) i (Finset.notMem_erase _ _),
    hd,Complex.ofReal_zero,mul_zero]

/-- Gauge shift at any supported leg, for the actual amplitude and proved Ward identity. -/
theorem supported_gauge_shift {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (S : Finset (Fin n)) (root i : Fin n) (hroot : root ∈ S) (hi : i ∈ S)
    (hcons : (∑ k ∈ S, p k) = 0) (hp : ∀ k ∈ S, dot (p k) (p k) = 0)
    (hε : ∀ k ∈ S, k ≠ i → dot (p k) (ε k) = 0)
    (hP : InternalChannelsRegular p (S.erase i)) (r : ℝ) :
    supportedAmplitude p (Function.update ε i (ε i+r • p i)) c S root =
      supportedAmplitude p ε c S root := by
  rw [supported_leg_linear p ε c S root i hroot hi hcons]
  rw [supported_amplitude_root_independent p (Function.update ε i (p i)) c S root i hroot hi hcons,
    supported_ward p ε c S i hi hcons hp hε hP]
  simp

theorem amplitude_gauge_shift {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (root i : Fin n) (hcons : (∑ k, p k) = 0) (hp : ∀ k, dot (p k) (p k) = 0)
    (hε : ∀ k, k ≠ i → dot (p k) (ε k) = 0)
    (hP : InternalChannelsRegular p (Finset.univ.erase i)) (r : ℝ) :
    amplitude p (Function.update ε i (ε i+r • p i)) c root = amplitude p ε c root := by
  simpa only [supportedAmplitude,Finset.card_univ,Fintype.card_fin,amplitude] using
    supported_gauge_shift p ε c Finset.univ root i (Finset.mem_univ _) (Finset.mem_univ _)
      (by simpa using hcons) (fun k _ => hp k) (fun k _ => hε k) hP r

/-- The reference-gauge replacement is an actual allowed gauge shift. -/
theorem supported_referenceGauge {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (S : Finset (Fin n)) (root i : Fin n) (hroot : root ∈ S) (hi : i ∈ S)
    (hcons : (∑ k ∈ S, p k) = 0) (hp : ∀ k ∈ S, dot (p k) (p k) = 0)
    (hε : ∀ k ∈ S, k ≠ i → dot (p k) (ε k) = 0)
    (hP : InternalChannelsRegular p (S.erase i)) (r : R4) :
    supportedAmplitude p (Function.update ε i (TreeSoftRecoil.referenceGauge (p i) r (ε i))) c S root =
      supportedAmplitude p ε c S root := by
  simpa only [TreeSoftRecoil.referenceGauge,sub_eq_add_neg,neg_smul] using
    supported_gauge_shift p ε c S root i hroot hi hcons hp hε hP (-(dot r (ε i)/dot r (p i)))

/-- Fix each of the two recoil polarizations against its partner momentum. -/
def recoilGauge {n : ℕ} (p ε : Fin n → R4) (i j : Fin n) : Fin n → R4 :=
  Function.update (Function.update ε i (TreeSoftRecoil.referenceGauge (p i) (p j) (ε i)))
    j (TreeSoftRecoil.referenceGauge (p j) (p i) (ε j))

theorem recoilGauge_transverse {n : ℕ} (p ε : Fin n → R4) (i j : Fin n)
    (hp : ∀ k, dot (p k) (p k) = 0) (hε : ∀ k, dot (p k) (ε k) = 0)
    (hpr : dot (p i) (p j) ≠ 0) : ∀ k, dot (p k) (recoilGauge p ε i j k) = 0 := by
  have hrp : dot (p j) (p i) ≠ 0 := by rwa [dot_comm]
  intro k
  by_cases hkj : k = j
  · subst k
    simpa [recoilGauge] using
      (TreeSoftRecoil.referenceGauge_transverse (p j) (p i) (ε j) (hp j) (hε j) hpr).1
  · by_cases hki : k = i
    · subst k
      simpa [recoilGauge,hkj] using
        (TreeSoftRecoil.referenceGauge_transverse (p i) (p j) (ε i) (hp i) (hε i) hrp).1
    · simpa [recoilGauge,hki,hkj] using hε k

theorem recoilGauge_reference {n : ℕ} (p ε : Fin n → R4) (i j : Fin n) (hij : i ≠ j)
    (hp : ∀ k, dot (p k) (p k) = 0) (hε : ∀ k, dot (p k) (ε k) = 0)
    (hpr : dot (p i) (p j) ≠ 0) :
    dot (p j) (recoilGauge p ε i j i) = 0 ∧ dot (p i) (recoilGauge p ε i j j) = 0 := by
  have hrp : dot (p j) (p i) ≠ 0 := by rwa [dot_comm]
  constructor
  · simpa [recoilGauge,hij] using
      (TreeSoftRecoil.referenceGauge_transverse (p i) (p j) (ε i) (hp i) (hε i) hrp).2
  · simpa [recoilGauge] using
      (TreeSoftRecoil.referenceGauge_transverse (p j) (p i) (ε j) (hp j) (hε j) hpr).2

/-- Same-leg physical polarization inner products are unchanged. -/
theorem recoilGauge_pairing {n : ℕ} (p ε η : Fin n → R4) (i j : Fin n)
    (hp : ∀ k, dot (p k) (p k) = 0) (hε : ∀ k, dot (p k) (ε k) = 0)
    (hη : ∀ k, dot (p k) (η k) = 0) :
    ∀ k, dot (recoilGauge p ε i j k) (recoilGauge p η i j k) = dot (ε k) (η k) := by
  intro k
  by_cases hkj : k = j
  · subst k
    simpa [recoilGauge] using TreeSoftRecoil.referenceGauge_pairing
      (p j) (p i) (ε j) (η j) (hp j) (hε j) (hη j)
  · by_cases hki : k = i
    · subst k
      simpa [recoilGauge,hkj] using TreeSoftRecoil.referenceGauge_pairing
        (p i) (p j) (ε i) (η i) (hp i) (hε i) (hη i)
    · simp [recoilGauge,hki,hkj]

theorem supported_recoilGauge {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (S : Finset (Fin n)) (root i j : Fin n) (hroot : root ∈ S) (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) (hcons : (∑ k ∈ S, p k) = 0) (hp : ∀ k ∈ S, dot (p k) (p k) = 0)
    (hε : ∀ k ∈ S, dot (p k) (ε k) = 0) (hpr : dot (p i) (p j) ≠ 0)
    (hPi : InternalChannelsRegular p (S.erase i)) (hPj : InternalChannelsRegular p (S.erase j)) :
    supportedAmplitude p (recoilGauge p ε i j) c S root = supportedAmplitude p ε c S root := by
  have hrp : dot (p j) (p i) ≠ 0 := by rwa [dot_comm]
  let η := Function.update ε i (TreeSoftRecoil.referenceGauge (p i) (p j) (ε i))
  have hη : ∀ k ∈ S, dot (p k) (η k) = 0 := by
    intro k hk
    by_cases hki : k = i
    · subst k
      simpa [η] using
        (TreeSoftRecoil.referenceGauge_transverse (p i) (p j) (ε i) (hp i hi) (hε i hi) hrp).1
    · simpa [η,hki] using hε k hk
  have hfirst := supported_referenceGauge p ε c S root i hroot hi hcons hp
    (fun k hk _ => hε k hk) hPi (p j)
  have hsecond := supported_referenceGauge p η c S root j hroot hj hcons hp
    (fun k hk _ => hη k hk) hPj (p i)
  have he : Function.update η j (TreeSoftRecoil.referenceGauge (p j) (p i) (η j)) =
      recoilGauge p ε i j := by simp [η,recoilGauge,Ne.symm hij]
  rw [he] at hsecond
  exact hsecond.trans hfirst

theorem amplitude_leg_linear {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (root i : Fin n) (hcons : (∑ k, p k) = 0) (B C : R4) (r : ℝ) :
    amplitude p (Function.update ε i (B+r • C)) c root =
      amplitude p (Function.update ε i B) c root +
      (r : ℂ) * amplitude p (Function.update ε i C) c root := by
  simpa only [supportedAmplitude,Finset.card_univ,Fintype.card_fin,amplitude] using
    supported_leg_linear p ε c Finset.univ root i (Finset.mem_univ _) (Finset.mem_univ _)
      (by simpa using hcons) B C r

theorem amplitude_recoilGauge {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (root i j : Fin n) (hij : i ≠ j) (hcons : (∑ k, p k) = 0)
    (hp : ∀ k, dot (p k) (p k) = 0) (hε : ∀ k, dot (p k) (ε k) = 0)
    (hpr : dot (p i) (p j) ≠ 0)
    (hPi : InternalChannelsRegular p (Finset.univ.erase i))
    (hPj : InternalChannelsRegular p (Finset.univ.erase j)) :
    amplitude p (recoilGauge p ε i j) c root = amplitude p ε c root := by
  simpa only [supportedAmplitude,Finset.card_univ,Fintype.card_fin,amplitude] using
    supported_recoilGauge p ε c Finset.univ root i j (Finset.mem_univ _)
      (Finset.mem_univ _) (Finset.mem_univ _) hij (by simpa using hcons)
      (fun k _ => hp k) (fun k _ => hε k) hpr hPi hPj

/-- The finite recoil family now needs only ordinary initial transversality.
The gauge-fixed baseline is amplitude-equivalent by `supported_recoilGauge`. -/
theorem gauge_recoil_eventually_full_valid {n : ℕ} (p ε : Fin n → R4) (i j : Fin n) (hij : i ≠ j)
    (q E : R4) (hcons : (∑ k, p k) = 0) (hp : ∀ k, dot (p k) (p k) = 0)
    (hq : dot q q = 0) (hε : ∀ k, dot (p k) (ε k) = 0)
    (hE : dot q E = 0) (hpr : dot (p i) (p j) ≠ 0) :
    ∀ᶠ t in nhds (0 : ℝ),
      (∑ k, TreeRecoilFamily.fullMomenta p i j q t k) = 0 ∧
      (∀ k, dot (TreeRecoilFamily.fullMomenta p i j q t k)
        (TreeRecoilFamily.fullMomenta p i j q t k) = 0) ∧
      (∀ k, dot (TreeRecoilFamily.fullMomenta p i j q t k)
        (TreeRecoilFamily.fullPolarizations p (recoilGauge p ε i j) i j q E t k) = 0) :=
  TreeRecoilFamily.eventually_full_valid p (recoilGauge p ε i j) i j hij q E hcons hp hq
    (recoilGauge_transverse p ε i j hp hε hpr)
    (recoilGauge_reference p ε i j hij hp hε hpr).1 hE hpr

#print axioms supported_root_linear
#print axioms supported_leg_linear
#print axioms supported_ward
#print axioms supported_gauge_shift
#print axioms amplitude_gauge_shift
#print axioms amplitude_leg_linear
#print axioms amplitude_recoilGauge
#print axioms supported_recoilGauge
#print axioms recoilGauge_reference
#print axioms recoilGauge_pairing
#print axioms gauge_recoil_eventually_full_valid
end Color.TreeGaugeShift
