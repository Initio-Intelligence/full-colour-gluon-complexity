import GluonHardness.TreeWardTheorem

/-! Continuity of actual finite tree currents away from their internal poles. -/
noncomputable section
namespace Color.TreeCurrentContinuity
open FourGluonSeed TreeAmplitudeModel TreePartitions

theorem continuousAt_sum {ι V : Type*} [TopologicalSpace V] [AddCommMonoid V]
    [ContinuousAdd V] (s : Finset ι) (F : ι → ℝ → V) (t : ℝ)
    (h : ∀ i ∈ s, ContinuousAt (F i) t) : ContinuousAt (fun x => ∑ i ∈ s, F i x) t := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty => intro h; simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : V)) t)
  | @insert i s hi ih =>
      intro h
      simpa only [Finset.sum_insert hi, Pi.add_def] using
        (h i (Finset.mem_insert_self _ _)).add
          (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem continuousAt_dot (P Q : ℝ → R4) (t : ℝ)
    (hP : ContinuousAt P t) (hQ : ContinuousAt Q t) :
    ContinuousAt (fun s => dot (P s) (Q s)) t := by
  have hP' := continuousAt_pi.mp hP
  have hQ' := continuousAt_pi.mp hQ
  exact (((hP' 0).mul (hQ' 0)).sub ((hP' 1).mul (hQ' 1))).sub
    ((hP' 2).mul (hQ' 2)) |>.sub ((hP' 3).mul (hQ' 3))

theorem continuousAt_cubicVertex (a b c : ColorIndex) (p q B C : ℝ → R4) (t : ℝ)
    (hp : ContinuousAt p t) (hq : ContinuousAt q t)
    (hB : ContinuousAt B t) (hC : ContinuousAt C t) :
    ContinuousAt (fun s => cubicVertex a b c (p s) (q s) (B s) (C s)) t := by
  change ContinuousAt ((fun _ : ℝ => structureConstant b c a) •
    (fun s => cubicCurrent (p s) (q s) (-(p s+q s)) (B s) (C s))) t
  apply continuousAt_const.smul
  apply continuousAt_pi.mpr
  intro μ
  exact ((continuousAt_dot B C t hB hC).mul
      ((continuousAt_pi.mp hp μ).sub (continuousAt_pi.mp hq μ))).add
    ((continuousAt_dot B _ t hB (hq.sub ((hp.add hq).neg))).mul (continuousAt_pi.mp hC μ))
      |>.add ((continuousAt_dot C _ t hC (((hp.add hq).neg).sub hp)).mul (continuousAt_pi.mp hB μ))

theorem continuousAt_quarticVertex (a b c d : ColorIndex) (B C D : ℝ → R4) (t : ℝ)
    (hB : ContinuousAt B t) (hC : ContinuousAt C t) (hD : ContinuousAt D t) :
    ContinuousAt (fun s => quarticVertex a b c d (B s) (C s) (D s)) t := by
  apply continuousAt_pi.mpr
  intro μ
  apply continuousAt_sum
  intro e _
  have hBμ := continuousAt_pi.mp hB μ
  have hCμ := continuousAt_pi.mp hC μ
  have hDμ := continuousAt_pi.mp hD μ
  have hBC := continuousAt_dot B C t hB hC
  have hBD := continuousAt_dot B D t hB hD
  have hCD := continuousAt_dot C D t hC hD
  exact ((continuousAt_const.mul ((hCμ.mul hBD).sub (hDμ.mul hBC))).add
    (continuousAt_const.mul ((hBμ.mul hCD).sub (hDμ.mul hBC)))).add
    (continuousAt_const.mul ((hBμ.mul hCD).sub (hCμ.mul hBD)))

theorem continuousAt_joinTwo (p q : ℝ → R4) (B C : ℝ → Current) (t : ℝ)
    (hp : ContinuousAt p t) (hq : ContinuousAt q t)
    (hB : ContinuousAt B t) (hC : ContinuousAt C t) :
    ContinuousAt (fun s => joinTwo (p s) (q s) (B s) (C s)) t := by
  apply continuousAt_pi.mpr
  intro a
  apply continuousAt_sum
  intro b _
  apply continuousAt_sum
  intro c _
  exact continuousAt_cubicVertex a b c p q _ _ t hp hq
    (continuousAt_pi.mp hB b) (continuousAt_pi.mp hC c)

theorem continuousAt_joinThree (B C D : ℝ → Current) (t : ℝ)
    (hB : ContinuousAt B t) (hC : ContinuousAt C t) (hD : ContinuousAt D t) :
    ContinuousAt (fun s => joinThree (B s) (C s) (D s)) t := by
  apply continuousAt_pi.mpr
  intro a
  apply continuousAt_sum
  intro b _
  apply continuousAt_sum
  intro c _
  apply continuousAt_sum
  intro d _
  exact continuousAt_quarticVertex a b c d _ _ _ t
    (continuousAt_pi.mp hB b) (continuousAt_pi.mp hC c) (continuousAt_pi.mp hD d)

theorem tree_momentum_continuousAt {n : ℕ} (p : ℝ → Fin n → R4) (t : ℝ)
    (hp : ContinuousAt p t) (T : Tree n) :
    ContinuousAt (fun s => T.momentum (p s)) t := by
  induction T with
  | leaf i => simpa only [Tree.momentum, Function.comp_def] using (continuous_apply i).continuousAt.comp hp
  | cubic T U hT hU => simpa only [Tree.momentum, Pi.add_def] using hT.add hU
  | quartic T U V hT hU hV => simpa only [Tree.momentum, Pi.add_def] using (hT.add hU).add hV

theorem tree_current_continuousAt {n : ℕ} (p ε : ℝ → Fin n → R4)
    (c : Fin n → ColorIndex) (t : ℝ) (hp : ContinuousAt p t) (hε : ContinuousAt ε t)
    (T : Tree n) (hR : T.Regular (p t)) :
    ContinuousAt (fun s => T.current (p s) (ε s) c) t := by
  induction T with
  | leaf i =>
      apply continuousAt_pi.mpr
      intro a
      by_cases ha : a = c i
      · simpa only [Tree.current,ha,if_true] using (continuousAt_pi.mp hε i)
      · simpa only [Tree.current,ha,if_false] using
          (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : R4)) t)
  | cubic T U hT hU =>
      have hTC := hT hR.1
      have hUC := hU hR.2.1
      have hTP := tree_momentum_continuousAt p t hp T
      have hUP := tree_momentum_continuousAt p t hp U
      have hd := continuousAt_dot _ _ t (hTP.add hUP) (hTP.add hUP)
      exact (hd.inv₀ hR.2.2).smul (continuousAt_joinTwo _ _ _ _ t hTP hUP hTC hUC)
  | quartic T U V hT hU hV =>
      have hTC := hT hR.1
      have hUC := hU hR.2.1
      have hVC := hV hR.2.2.1
      have hTP := tree_momentum_continuousAt p t hp T
      have hUP := tree_momentum_continuousAt p t hp U
      have hVP := tree_momentum_continuousAt p t hp V
      have hd := continuousAt_dot _ _ t ((hTP.add hUP).add hVP) ((hTP.add hUP).add hVP)
      exact (hd.inv₀ hR.2.2.2).smul (continuousAt_joinThree _ _ _ t hTC hUC hVC)

theorem tree_amputated_continuousAt {n : ℕ} (p ε : ℝ → Fin n → R4)
    (c : Fin n → ColorIndex) (t : ℝ) (hp : ContinuousAt p t) (hε : ContinuousAt ε t)
    (T : Tree n) (hR : T.AmputatedRegular (p t)) :
    ContinuousAt (fun s => T.amputated (p s) (ε s) c) t := by
  cases T with
  | leaf i =>
      apply continuousAt_pi.mpr
      intro a
      by_cases ha : a = c i
      · simpa only [Tree.amputated,ha,if_true] using (continuousAt_pi.mp hε i)
      · simpa only [Tree.amputated,ha,if_false] using
          (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : R4)) t)
  | cubic T U =>
      exact continuousAt_joinTwo _ _ _ _ t (tree_momentum_continuousAt p t hp T)
        (tree_momentum_continuousAt p t hp U)
        (tree_current_continuousAt p ε c t hp hε T hR.1)
        (tree_current_continuousAt p ε c t hp hε U hR.2)
  | quartic T U V =>
      exact continuousAt_joinThree _ _ _ t
        (tree_current_continuousAt p ε c t hp hε T hR.1)
        (tree_current_continuousAt p ε c t hp hε U hR.2.1)
        (tree_current_continuousAt p ε c t hp hε V hR.2.2)

theorem amputatedCurrent_continuousAt_of_diagrams {n : ℕ} (p ε : ℝ → Fin n → R4)
    (c : Fin n → ColorIndex) (t : ℝ) (hp : ContinuousAt p t) (hε : ContinuousAt ε t)
    (S : Finset (Fin n)) (hR : ∀ T ∈ diagrams S, T.AmputatedRegular (p t)) :
    ContinuousAt (fun s => amputatedCurrent (p s) (ε s) c S) t := by
  unfold amputatedCurrent
  apply continuousAt_sum
  intro T hT
  exact tree_amputated_continuousAt p ε c t hp hε T (hR T hT)

theorem ternary_subsets {n : ℕ} {S : Finset (Fin n)} (P : TernaryPartition S) :
    P.val.1.1 ⊆ S ∧ P.val.1.2 ⊆ S ∧ P.val.2 ⊆ S := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [← P.property.2.2.2.2.2.1]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  · intro i hi
    rw [← P.property.2.2.2.2.2.1]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hi)
  · intro i hi
    rw [← P.property.2.2.2.2.2.1]
    exact Finset.mem_union_right _ hi

/-- Uniform nonzero subset channels imply regularity of every actual propagated tree. -/
theorem diagram_regular {n : ℕ} (p : Fin n → R4) (S : Finset (Fin n)) (T : Tree n)
    (hT : T ∈ diagrams S)
    (hR : ∀ A ⊆ S, 2 ≤ A.card → dot (subsetMomentum p A) (subsetMomentum p A) ≠ 0) :
    T.Regular p := by
  induction T generalizing S with
  | leaf i => trivial
  | cubic T U ihT ihU =>
      let P := cubicPartition (⟨(T,U),hT⟩ : CubicCut S)
      have hsub := TreeWardInduction.binary_subsets P
      have hch := cubic_children S T U hT
      refine ⟨ihT _ hch.1 (fun A hA h2 => hR A (hA.trans hsub.1) h2),
        ihU _ hch.2.1 (fun A hA h2 => hR A (hA.trans hsub.2) h2),?_⟩
      have hm := diagram_momentum p (⟨Tree.cubic T U,hT⟩ : Diagram S)
      change dot ((Tree.cubic T U).momentum p) ((Tree.cubic T U).momentum p) ≠ 0
      rw [hm]
      apply hR S Finset.Subset.rfl
      have hc := binary_card_lt P
      have hp := Finset.card_pos.mpr P.property.1
      omega
  | quartic T U V ihT ihU ihV =>
      let P := quarticPartition (⟨((T,U),V),hT⟩ : QuarticCut S)
      have hsub := ternary_subsets P
      have hch := quartic_children S T U V hT
      refine ⟨ihT _ hch.1 (fun A hA h2 => hR A (hA.trans hsub.1) h2),
        ihU _ hch.2.1 (fun A hA h2 => hR A (hA.trans hsub.2.1) h2),
        ihV _ hch.2.2.1 (fun A hA h2 => hR A (hA.trans hsub.2.2) h2),?_⟩
      have hm := diagram_momentum p (⟨Tree.quartic T U V,hT⟩ : Diagram S)
      change dot ((Tree.quartic T U V).momentum p) ((Tree.quartic T U V).momentum p) ≠ 0
      rw [hm]
      apply hR S Finset.Subset.rfl
      have hc := ternary_card_lt P
      have hp := Finset.card_pos.mpr P.property.1
      omega

/-- Proper subset nonresonance is enough for an amputated tree, even when its
external root momentum is null. -/
theorem diagram_amputated_regular {n : ℕ} (p : Fin n → R4) (S : Finset (Fin n)) (T : Tree n)
    (hT : T ∈ diagrams S) (hR : TreeWardTheorem.InternalChannelsRegular p S) :
    T.AmputatedRegular p := by
  cases T with
  | leaf i => trivial
  | cubic T U =>
      let P := cubicPartition (⟨(T,U),hT⟩ : CubicCut S)
      have hsub := TreeWardInduction.binary_subsets P
      have hc := binary_card_lt P
      have hch := cubic_children S T U hT
      exact ⟨diagram_regular p _ T hch.1 (fun A hA h2 =>
        hR A (hA.trans hsub.1) h2 ((Finset.card_le_card hA).trans_lt hc.1)),
        diagram_regular p _ U hch.2.1 (fun A hA h2 =>
        hR A (hA.trans hsub.2) h2 ((Finset.card_le_card hA).trans_lt hc.2))⟩
  | quartic T U V =>
      let P := quarticPartition (⟨((T,U),V),hT⟩ : QuarticCut S)
      have hsub := ternary_subsets P
      have hc := ternary_card_lt P
      have hch := quartic_children S T U V hT
      exact ⟨diagram_regular p _ T hch.1 (fun A hA h2 =>
        hR A (hA.trans hsub.1) h2 ((Finset.card_le_card hA).trans_lt hc.1)),
        diagram_regular p _ U hch.2.1 (fun A hA h2 =>
        hR A (hA.trans hsub.2.1) h2 ((Finset.card_le_card hA).trans_lt hc.2.1)),
        diagram_regular p _ V hch.2.2.1 (fun A hA h2 =>
        hR A (hA.trans hsub.2.2) h2 ((Finset.card_le_card hA).trans_lt hc.2.2))⟩

theorem amputatedCurrent_continuousAt {n : ℕ} (p ε : ℝ → Fin n → R4)
    (c : Fin n → ColorIndex) (t : ℝ) (hp : ContinuousAt p t) (hε : ContinuousAt ε t)
    (S : Finset (Fin n)) (hR : TreeWardTheorem.InternalChannelsRegular (p t) S) :
    ContinuousAt (fun s => amputatedCurrent (p s) (ε s) c S) t :=
  amputatedCurrent_continuousAt_of_diagrams p ε c t hp hε S
    (fun T hT => diagram_amputated_regular (p t) S T hT hR)

theorem continuousAt_subsetMomentum {n : ℕ} (p : ℝ → Fin n → R4) (t : ℝ)
    (hp : ContinuousAt p t) (S : Finset (Fin n)) :
    ContinuousAt (fun s => subsetMomentum (p s) S) t := by
  apply continuousAt_sum
  intro i _
  exact continuousAt_pi.mp hp i

theorem summedCurrent_continuousAt {n : ℕ} (p ε : ℝ → Fin n → R4)
    (c : Fin n → ColorIndex) (t : ℝ) (hp : ContinuousAt p t) (hε : ContinuousAt ε t)
    (S : Finset (Fin n))
    (hR : ∀ A ⊆ S, 2 ≤ A.card →
      dot (subsetMomentum (p t) A) (subsetMomentum (p t) A) ≠ 0) :
    ContinuousAt (fun s => TreeCurrentRecursion.summedCurrent (p s) (ε s) c S) t := by
  apply continuousAt_sum
  intro T _
  exact tree_current_continuousAt p ε c t hp hε T.val (diagram_regular (p t) S T.val T.property hR)

open Filter Topology in
theorem eventually_internal_regular {n : ℕ} (p : ℝ → Fin n → R4) (t : ℝ)
    (hp : ContinuousAt p t) (S : Finset (Fin n))
    (hR : TreeWardTheorem.InternalChannelsRegular (p t) S) :
    ∀ᶠ s in 𝓝 t, TreeWardTheorem.InternalChannelsRegular (p s) S := by
  have hall : ∀ A : Finset (Fin n), ∀ᶠ s in 𝓝 t,
      A ⊆ S → 2 ≤ A.card → A.card < S.card →
      dot (subsetMomentum (p s) A) (subsetMomentum (p s) A) ≠ 0 := by
    intro A
    by_cases h : A ⊆ S ∧ 2 ≤ A.card ∧ A.card < S.card
    · have hm := continuousAt_subsetMomentum p t hp A
      exact ((continuousAt_dot _ _ t hm hm).eventually_ne (hR A h.1 h.2.1 h.2.2)).mono
        (fun s hs _ _ _ => hs)
    · exact Filter.Eventually.of_forall (fun s hA h2 hlt => (h ⟨hA,h2,hlt⟩).elim)
  exact Filter.eventually_all.mpr hall

#print axioms summedCurrent_continuousAt
#print axioms eventually_internal_regular
#print axioms diagram_amputated_regular
#print axioms amputatedCurrent_continuousAt
#print axioms tree_current_continuousAt
#print axioms tree_amputated_continuousAt
#print axioms amputatedCurrent_continuousAt_of_diagrams
end Color.TreeCurrentContinuity
