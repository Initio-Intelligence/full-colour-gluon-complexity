import GluonHardness.MultiSoftChannelUnits

/-! Joint ratio-coordinate channel factors. These continuous units are defined
on the whole parameter space near the origin, rather than only its diagonal. -/
noncomputable section
namespace Color.MultiSoftJointChannels
open FourGluonSeed TreeAmplitudeModel TreeSoftRecoil MultiSoftRecoil
open MultiSoftLeadingPowers MultiSoftChannelUnits Filter Topology

abbrev Ratios (m : ℕ) := Fin m → ℝ

def tailEnergy {m : ℕ} (t : Ratios m) (a i : Fin m) : ℝ := ∏ j ∈ Finset.Ioc a i, t j

def softSum {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) (t : Ratios m) : R4 :=
  ∑ i ∈ I, ratioEnergy t i • q i

def softTail {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) (a : Fin m) (t : Ratios m) : R4 :=
  ∑ i ∈ I, tailEnergy t a i • q i

def jointMomenta {m : ℕ} (q : Fin m → R4) (t : Ratios m) : Fin 4 ⊕ Fin m → R4 :=
  momenta q (ratioEnergy t)

def channel {m : ℕ} (q : Fin m → R4) (A : Finset (Fin 4 ⊕ Fin m)) (t : Ratios m) : ℝ :=
  dot (∑ i ∈ A, jointMomenta q t i) (∑ i ∈ A, jointMomenta q t i)

theorem ratioEnergy_factor {m : ℕ} (t : Ratios m) (a i : Fin m) (hai : a ≤ i) :
    ratioEnergy t i=ratioEnergy t a*tailEnergy t a i := by
  unfold ratioEnergy tailEnergy
  rw [← Finset.prod_union (Finset.Iic_disjoint_Ioc (le_refl a)),Finset.Iic_union_Ioc_eq_Iic hai]

theorem tailEnergy_self {m : ℕ} (t : Ratios m) (a : Fin m) : tailEnergy t a a=1 := by
  simp [tailEnergy]

theorem tailEnergy_zero {m : ℕ} (a i : Fin m) (hai : a < i) : tailEnergy (0 : Ratios m) a i=0 := by
  apply Finset.prod_eq_zero (Finset.mem_Ioc.mpr ⟨hai,le_refl i⟩)
  rfl

theorem ratioEnergy_continuous {m : ℕ} (i : Fin m) : Continuous (fun t : Ratios m => ratioEnergy t i) :=
  continuous_finsetProd _ (fun j _ => continuous_apply j)

theorem tailEnergy_continuous {m : ℕ} (a i : Fin m) : Continuous (fun t : Ratios m => tailEnergy t a i) :=
  continuous_finsetProd _ (fun j _ => continuous_apply j)

theorem softTail_continuous {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) (a : Fin m) :
    Continuous (softTail q I a) := continuous_finsetSum _
      (fun i _ => (tailEnergy_continuous a i).smul continuous_const)

theorem softSum_factor {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) (a : Fin m)
    (ha : ∀ i ∈ I, a ≤ i) (t : Ratios m) : softSum q I t=ratioEnergy t a • softTail q I a t := by
  simp only [softSum,softTail,Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ratioEnergy_factor t a i (ha i hi)]

theorem softTail_zero {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) (a : Fin m)
    (ha : a ∈ I) (hm : ∀ i ∈ I, a ≤ i) : softTail q I a 0=q a := by
  unfold softTail
  rw [Finset.sum_eq_single a]
  · rw [tailEnergy_self,one_smul]
  · intro i hi hia
    rw [tailEnergy_zero a i (lt_of_le_of_ne (hm i hi) (Ne.symm hia)),zero_smul]
  · exact fun h => (h ha).elim

theorem softSum_split {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m))
    (a b : Fin m) (ha : a ∈ I) (hb : ∀ i ∈ I.erase a, b ≤ i) (t : Ratios m) :
    softSum q I t=ratioEnergy t a • q a+ratioEnergy t b • softTail q (I.erase a) b t := by
  rw [← softSum_factor q (I.erase a) b hb t]
  unfold softSum
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem ha]
  simp only [Finset.sdiff_singleton_eq_erase]

theorem continuousAt_dot {X : Type*} [TopologicalSpace X] (P Q : X → R4) (x : X)
    (hP : ContinuousAt P x) (hQ : ContinuousAt Q x) :
    ContinuousAt (fun t => dot (P t) (Q t)) x := by
  have hp := continuousAt_pi.mp hP
  have hq := continuousAt_pi.mp hQ
  exact (((hp 0).mul (hq 0)).sub ((hp 1).mul (hq 1))).sub
    ((hp 2).mul (hq 2)) |>.sub ((hp 3).mul (hq 3))

theorem outgoing_continuous {m : ℕ} (q : Fin m → R4) :
    Continuous (fun t : Ratios m => totalOutgoing q (ratioEnergy t)) := by
  exact continuous_const.add (continuous_finsetSum _
    (fun i _ => (ratioEnergy_continuous i).smul continuous_const))

theorem outgoing_zero {m : ℕ} (q : Fin m → R4) : totalOutgoing q (ratioEnergy (0 : Ratios m))=base := by
  simp [ratioEnergy_zero,totalOutgoing]

theorem denominator_nonzero {m : ℕ} (q : Fin m → R4) :
    ∀ᶠ t in 𝓝 (0 : Ratios m), dot (totalOutgoing q (ratioEnergy t)) ell ≠ 0 := by
  apply (continuousAt_dot _ _ 0 (outgoing_continuous q).continuousAt continuousAt_const).eventually_ne
  rw [outgoing_zero]
  norm_num [dot,base,ell,Matrix.cons_val_two,Matrix.cons_val_three]

theorem jointMomenta_continuousAt {m : ℕ} (q : Fin m → R4) : ContinuousAt (jointMomenta q) 0 := by
  have hQ := (outgoing_continuous q).continuousAt (x := (0 : Ratios m))
  have hn : dot (totalOutgoing q (ratioEnergy (0 : Ratios m))) ell ≠ 0 := by
    rw [outgoing_zero]
    norm_num [dot,base,ell,Matrix.cons_val_two,Matrix.cons_val_three]
  have hFirst : ContinuousAt (fun t : Ratios m => incomingFirst (totalOutgoing q (ratioEnergy t))) 0 :=
    ((continuousAt_dot _ _ 0 hQ hQ).div
      (continuousAt_const.mul (continuousAt_dot _ _ 0 hQ continuousAt_const))
      (mul_ne_zero (by norm_num) hn)).smul continuousAt_const
  apply continuousAt_pi.mpr
  intro i
  cases i with
  | inl i =>
    simp only [jointMomenta,momenta]
    split_ifs
    · exact hFirst.neg
    · exact (hQ.sub hFirst).neg
    · exact continuousAt_const
  | inr i => exact (ratioEnergy_continuous i).continuousAt.smul continuousAt_const

def pureUnit {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) (a b : Fin m) (t : Ratios m) : ℝ :=
  2*dot (q a) (softTail q (I.erase a) b t)+
    tailEnergy t a b*dot (softTail q (I.erase a) b t) (softTail q (I.erase a) b t)

theorem channel_pure {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) (t : Ratios m) :
    channel q (softSet I) t=dot (softSum q I t) (softSum q I t) := by
  simp only [channel,softSet,Finset.sum_map]
  rfl

theorem pure_factor {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) (a b : Fin m)
    (ha : a ∈ I) (hab : a < b) (hb : ∀ i ∈ I.erase a, b ≤ i) (hq : dot (q a) (q a)=0)
    (t : Ratios m) :
    channel q (softSet I) t=ratioEnergy t a*ratioEnergy t b*pureUnit q I a b t := by
  rw [channel_pure,softSum_split q I a b ha hb t]
  simp only [dot_add_left,dot_add_right,dot_smul_left,dot_smul_right,hq,mul_zero,zero_add]
  rw [dot_comm (softTail q (I.erase a) b t) (q a),ratioEnergy_factor t a b (le_of_lt hab)]
  unfold pureUnit
  ring

theorem pureUnit_continuousAt {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) (a b : Fin m) :
    ContinuousAt (pureUnit q I a b) 0 := by
  have hB := (softTail_continuous q (I.erase a) b).continuousAt (x := (0 : Ratios m))
  exact (continuousAt_const.mul (continuousAt_dot _ _ 0 continuousAt_const hB)).add
    ((tailEnergy_continuous a b).continuousAt.mul (continuousAt_dot _ _ 0 hB hB))

theorem pureUnit_zero {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) (a b : Fin m)
    (hab : a < b) (hbI : b ∈ I.erase a) (hb : ∀ i ∈ I.erase a, b ≤ i) :
    pureUnit q I a b 0=2*dot (q a) (q b) := by
  simp only [pureUnit,softTail_zero q (I.erase a) b hbI hb,tailEnergy_zero a b hab,zero_mul,add_zero]


def oneUnit {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) (h : Fin 4) (a : Fin m) (t : Ratios m) : ℝ :=
  2*dot (jointMomenta q t (.inl h)) (softTail q I a t)+
    ratioEnergy t a*dot (softTail q I a t) (softTail q I a t)

theorem channel_one {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) (h : Fin 4) (t : Ratios m) :
    channel q (insert (.inl h) (softSet I)) t =
      dot (jointMomenta q t (.inl h)+softSum q I t) (jointMomenta q t (.inl h)+softSum q I t) := by
  have hn : Sum.inl h ∉ softSet I := by simp [softSet]
  unfold channel
  rw [Finset.sum_insert hn]
  simp only [softSet,Finset.sum_map]
  rfl

theorem one_factor {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) (h : Fin 4) (a : Fin m)
    (ha : ∀ i ∈ I, a ≤ i) (hq : ∀ i, dot (q i) (q i)=0) :
    ∀ᶠ t in 𝓝 (0 : Ratios m), channel q (insert (.inl h) (softSet I)) t=
      ratioEnergy t a*oneUnit q I h a t := by
  filter_upwards [denominator_nonzero q] with t ht
  rw [channel_one,softSum_factor q I a ha t]
  have hn := all_null q (ratioEnergy t) hq ht (.inl h)
  change dot (jointMomenta q t (.inl h)) (jointMomenta q t (.inl h))=0 at hn
  simp only [dot_add_left,dot_add_right,dot_smul_left,dot_smul_right,hn,zero_add]
  rw [dot_comm (softTail q I a t) (jointMomenta q t (.inl h))]
  unfold oneUnit
  ring

theorem oneUnit_continuousAt {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) (h : Fin 4) (a : Fin m) :
    ContinuousAt (oneUnit q I h a) 0 := by
  have hB := (softTail_continuous q I a).continuousAt (x := (0 : Ratios m))
  have hP := continuousAt_pi.mp (jointMomenta_continuousAt q) (.inl h)
  exact (continuousAt_const.mul (continuousAt_dot _ _ 0 hP hB)).add
    ((ratioEnergy_continuous a).continuousAt.mul (continuousAt_dot _ _ 0 hB hB))

theorem joint_hard_zero {m : ℕ} (q : Fin m → R4) (h : Fin 4) : jointMomenta q 0 (.inl h)=momentum h := by
  simp only [jointMomenta,ratioEnergy_zero,seed_at_zero]

theorem oneUnit_zero {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) (h : Fin 4) (a : Fin m)
    (haI : a ∈ I) (ha : ∀ i ∈ I, a ≤ i) : oneUnit q I h a 0=2*dot (momentum h) (q a) := by
  simp only [oneUnit,softTail_zero q I a haI ha,joint_hard_zero,ratioEnergy_zero,Pi.zero_apply,
    zero_mul,add_zero]

theorem continuousAt_sum {X V ι : Type*} [TopologicalSpace X] [TopologicalSpace V]
    [AddCommMonoid V] [ContinuousAdd V] (s : Finset ι) (F : ι → X → V) (x : X)
    (h : ∀ i ∈ s, ContinuousAt (F i) x) : ContinuousAt (fun t => ∑ i ∈ s, F i t) x := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty => intro h; simpa using (continuousAt_const : ContinuousAt (fun _ : X => (0 : V)) x)
  | @insert i s hi ih =>
      intro h
      simpa only [Finset.sum_insert hi,Pi.add_def] using
        (h i (Finset.mem_insert_self _ _)).add
          (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem channel_continuousAt {m : ℕ} (q : Fin m → R4) (A : Finset (Fin 4 ⊕ Fin m)) :
    ContinuousAt (channel q A) 0 := by
  have hp : ContinuousAt (fun t : Ratios m => ∑ i ∈ A, jointMomenta q t i) 0 :=
    continuousAt_sum A _ 0 (fun i _ => continuousAt_pi.mp (jointMomenta_continuousAt q) i)
  exact continuousAt_dot _ _ 0 hp hp

theorem channel_complement {m : ℕ} (q : Fin m → R4) (A : Finset (Fin 4 ⊕ Fin m)) (t : Ratios m) :
    channel q Aᶜ t=channel q A t := by
  have he : (∑ i ∈ Aᶜ, jointMomenta q t i) = -(∑ i ∈ A, jointMomenta q t i) := by
    have hh := Finset.sum_add_sum_compl A (jointMomenta q t)
    rw [show (∑ i, jointMomenta q t i)=0 from conservation q (ratioEnergy t)] at hh
    exact eq_neg_of_add_eq_zero_right hh
  unfold channel
  rw [he]
  simp only [dot,Pi.neg_apply]
  ring

theorem channel_zero {m : ℕ} (q : Fin m → R4) (A : Finset (Fin 4 ⊕ Fin m)) :
    channel q A 0=dot (∑ i ∈ hardPart A, momentum i) (∑ i ∈ hardPart A, momentum i) := by
  have he : (∑ i ∈ A, jointMomenta q 0 i) = ∑ i ∈ hardPart A, momentum i := by
    conv_lhs => rw [← parts_union A]
    rw [Finset.sum_union (parts_disjoint _ _)]
    simp only [hardSet,softSet,Finset.sum_map,inlEmbedding,inrEmbedding,Function.Embedding.coeFn_mk,
      jointMomenta,ratioEnergy_zero,seed_at_zero,soft_at_zero,Finset.sum_const_zero,add_zero]
  unfold channel
  rw [he]

#print axioms ratioEnergy_factor
#print axioms jointMomenta_continuousAt
#print axioms pure_factor
#print axioms pureUnit_continuousAt
#print axioms pureUnit_zero
#print axioms one_factor
#print axioms oneUnit_continuousAt
#print axioms oneUnit_zero
#print axioms channel_complement
#print axioms channel_zero
end Color.MultiSoftJointChannels
