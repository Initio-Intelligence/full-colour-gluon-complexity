import GluonHardness.MHVOrientedColor
import GluonHardness.OrderedDiagramSets
noncomputable section
namespace Color.PhysicalPlanarExpansion
open FourGluonSeed (R4)
open TreeAmplitudeModel TreeComplexAmplitude PhysicalColorWordExpansion PhysicalDDMChains MHVPlaneTrees
open BinaryTreeOrientations OrderedDiagramSets MHVOrientedColor
theorem moment {n} (p : Fin n → R4) {t s : BTree n} (h : s∈variants t) :
    (embed s).momentum p=(embed t).momentum p := by
  simp only [TreePartitions.tree_momentum_sum,embed_labels]
  exact ((same_leaves h).map p).sum_eq

theorem kinetic_sign {n} (p : Fin n → R4) (ε : Fin n → C4) (t : BTree n) (hc : (embed t).Canonical)
    (s : BTree n) (hs : s∈variants t) (amp : Bool) :
    kinematic p ε (embed s) amp=sign s • kinematic p ε (embed t) amp := by
  induction t generalizing s amp with
  | leaf i =>
    simp only [variants,Finset.mem_singleton] at hs; subst s; simp [sign]
  | join t u ht hu =>
    change (embed t).Canonical ∧ (embed u).Canonical ∧ least t<least u at hc
    cases s with
    | leaf i => simp [variants] at hs
    | join l r =>
      simp only [variants,Finset.mem_union,join_mem] at hs
      rcases hs with hs|hs
      · cases amp <;> simp only [embed,kinematic,propagator,sign,ite_true,Bool.false_eq_true,ite_false] <;>
          rw [same_least hs.1,same_least hs.2,if_pos hc.2.2,one_mul,
            moment p hs.1,moment p hs.2,ht hc.1 _ hs.1 false,hu hc.2.1 _ hs.2 false,PhysicalSeparatedVertices.cubic_scale] <;>
          try exact smul_comm ..
      · cases amp <;> simp only [embed,kinematic,propagator,sign,ite_true,Bool.false_eq_true,ite_false] <;>
          rw [same_least hs.1,same_least hs.2,if_neg (not_lt_of_gt hc.2.2),neg_one_mul,
            moment p hs.1,moment p hs.2,ht hc.1 _ hs.2 false,hu hc.2.1 _ hs.1 false,PhysicalSeparatedVertices.cubic_scale,
            cubic_flip ((embed t).momentum p) ((embed u).momentum p)] <;>
          simp only [add_comm ((embed u).momentum p), smul_neg,neg_mul,neg_smul] <;> try rw [smul_comm]

theorem dot_smul (A B : C4) (z : ℂ) : cdot A (z • B)=z*cdot A B := by
  simpa only [one_smul,one_mul] using PhysicalSeparatedVertices.dot_scale 1 z A B

def weight {n} (p : Fin n → R4) (ε : Fin n → C4) (c : Fin n → ColorIndex) (a r : Fin n) (s : BTree n) :=
  cdot (ε r) (kinematic p ε (embed s) true)*firstWeight a (rawChain c a r) (labels s)

theorem tree_weight {n} (q : Spin) (p : Fin n → R4) (ε : Fin n → C4) (c : Fin n → ColorIndex)
    (a r : Fin n) (t : TreeAmplitudeModel.Tree n) (hc : t.Canonical) (hn : t.leaves.Nodup)
    (ha : a∈t.leaves) (hp : ∀ i∈t.leaves,Plane q (ε i)) :
    cdot (ε r) (amputated p ε c t (c r))=∑ s∈oriented t,weight p ε c a r s := by
  have H := MHVPlaneTrees.physical q p ε c t true hp
  simp only [ite_true] at H
  rw [H,PhysicalSeparatedVertices.pureCurrent,dot_smul,oriented]
  split <;> rename_i he
  · let T := shape t
    have hT : embed T=t := he
    have hL : labels T=t.leaves := by rw [←embed_labels,hT]
    have hC : (embed T).Canonical := hT.symm ▸ hc
    have hS := color_chain c a r T (hL ▸ ha)
    change color c T (c r)*cdot _ _=_
    rw [hS,anchored_head a T (hL ▸ ha) (hL ▸ hn),full T hC,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro o ho
    rw [weight,kinetic_sign p ε T hC o ho true,dot_smul,hT]; ring
  · rw [nonbinary_zero p ε t true he]; simp [cdot]

theorem dot_sum {α : Type*} (A : C4) (I : Finset α) (F : α → C4) :
    cdot A (∑ x∈I,F x)=∑ x∈I,cdot A (F x) := by
  simp only [cdot,Finset.sum_apply,Finset.mul_sum,Finset.sum_sub_distrib]

theorem dressed {n} (q : Spin) (p : Fin n → R4) (ε : Fin n → C4) (c : Fin n → ColorIndex) (a r : Fin n)
    (har : a≠r) (h : ∀ i,i≠r → Plane q (ε i)) :
    complexAmplitude p ε c r=phase n*∑ s∈allForms (Finset.univ.erase r),weight p ε c a r s := by
  rw [complexAmplitude,totalCurrent,Finset.sum_apply,dot_sum,sum_classify]
  congr 1; apply Finset.sum_congr rfl; intro t ht
  have hh := (mem_diagrams ..).mp ht
  have hm (i) : i∈t.leaves ↔ i≠r := by rw [←List.mem_toFinset,hh.2.2]; simp
  exact tree_weight q p ε c a r t hh.1 hh.2.1 ((hm _).mpr har) (fun i hi => h i ((hm i).mp hi))

def planarCurrent {n} (p : Fin n → R4) (ε : Fin n → C4) (w : List (Fin n)) (amp : Bool) :=
  ∑ s∈planar w,kinematic p ε (embed s) amp

theorem color_orders {n} (q : Spin) (p : Fin n → R4) (ε : Fin n → C4) (c : Fin n → ColorIndex) (a r : Fin n)
    (har : a≠r) (h : ∀ i,i≠r → Plane q (ε i)) (J : List (Fin n))
    (hn : J.Nodup) (hJ : J.toFinset=(Finset.univ.erase r).erase a) :
    complexAmplitude p ε c r=phase n*(J.permutations'.map (fun w =>
      rawChain c a r w*cdot (ε r) (planarCurrent p ε (a::w) true))).sum := by
  let S := Finset.univ.erase r
  let W := J.permutations'.toFinset
  have na : a∉J := by rw [←List.mem_toFinset,hJ]; simp
  have hperm : (J.permutations').Nodup := (List.permutations_perm_permutations' J).nodup_iff.mp (List.nodup_permutations J hn)
  have memW (w : List (Fin n)) : w∈W ↔ w.Perm J := by simp [W,List.mem_permutations']
  have fiber (w : List (Fin n)) (hw : w∈W) : (allForms S).filter (fun s => labels s=a::w)=planar (a::w) := by
    ext s; simp only [Finset.mem_filter,mem_forms,mem_planar,and_iff_right_iff_imp]
    intro he; rw [he]; have H := (memW w).mp hw
    have hua : a∈S := by simp [S,har]
    constructor
    · exact List.nodup_cons.mpr ⟨fun hz => na (H.mem_iff.mp hz),H.nodup_iff.mpr hn⟩
    · have heq : w.toFinset=J.toFinset := by ext i; simpa using H.mem_iff (a:=i)
      rw [List.toFinset_cons,heq,hJ,Finset.insert_erase hua]
  have unique (s : BTree n) (hs : s∈allForms S) :
      firstWeight a (rawChain c a r) (labels s)=∑ w∈W,if labels s=a::w then rawChain c a r w else 0 := by
    have ⟨hd,he⟩ := (mem_forms ..).mp hs
    cases hl : labels s with
    | nil => simp [firstWeight]
    | cons i l =>
      by_cases ha : a=i
      · subst i; simp only [hl,List.nodup_cons,List.toFinset_cons] at hd he
        have hL : l∈W := by
          apply (memW _).mpr; apply (List.perm_ext_iff_of_nodup hd.2 hn).mpr; intro i
          have hs' : l.toFinset=J.toFinset := by rw [hJ]; change l.toFinset=S.erase a; rw [←he,Finset.erase_insert (by simpa using hd.1)]
          rw [←List.mem_toFinset,hs',List.mem_toFinset]
        simp [firstWeight,hL]
      · simp [firstWeight,ha,Ne.symm ha]
  rw [dressed q p ε c a r har h,←List.sum_toFinset _ hperm]
  congr 1
  change (∑ s∈allForms S,weight p ε c a r s)=∑ w∈W,_
  calc
    _ = ∑ s∈allForms S,∑ w∈W,if labels s=a::w then rawChain c a r w*cdot (ε r) (kinematic p ε (embed s) true) else 0 := by
      apply Finset.sum_congr rfl; intro s hs; rw [weight,unique s hs,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro w _; split <;> simp [mul_comm]
    _ = _ := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro w hw
      rw [←Finset.sum_filter,fiber w hw,←Finset.mul_sum,←dot_sum]; rfl

end Color.PhysicalPlanarExpansion
