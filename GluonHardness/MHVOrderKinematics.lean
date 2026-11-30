import GluonHardness.PlanarFeynmanRecursion
import GluonHardness.RealOrderedParkeTaylor

noncomputable section
namespace Color.MHVOrderKinematics
open FourGluonSeed (R4 dot)
open PhysicalHelicitySpinors MHVPlaneTrees RealOrderedParkeTaylor SpinorEikonal
open PlanarFeynmanRecursion OrderedFeynmanCurrents OrderedDiagramSets
variable {n : ℕ}

def index (w : List (Fin n)) (hw : 0<w.length) (i : ℕ) := w[i%w.length]'(Nat.mod_lt _ hw)
theorem index_mem (w : List (Fin n)) (hw : 0<w.length) (i : ℕ) : index w hw i∈w := List.getElem_mem ..
theorem index_eq (w : List (Fin n)) (hw : 0<w.length) (i : ℕ) (hi : i<w.length) :
    index w hw i=w[i] := by simp [index,Nat.mod_eq_of_lt hi]
theorem index_word (w : List (Fin n)) (hw : 0<w.length) :
    OrderedDiagramSets.segment (index w hw) 0 w.length=w := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂; simp [OrderedDiagramSets.segment,index_eq _ _ i h₂]
theorem index_distinct (w : List (Fin n)) (hw : 0<w.length) (hn : w.Nodup) (i j : ℕ)
    (hi : i<w.length) (hj : j<w.length) (hne : i≠j) : index w hw i≠index w hw j := by
  rw [index_eq _ _ _ hi,index_eq _ _ _ hj]; exact fun hh => hne ((List.Nodup.getElem_inj_iff hn).mp hh)

theorem subword (f : ℕ → Fin n) (b k m : ℕ) (h : b+k≤m) :
    (OrderedDiagramSets.segment f b k).Sublist (OrderedDiagramSets.segment f 0 m) := by
  rw [show m=b+(k+(m-(b+k))) by omega,segment_add,segment_add f (0+b)]; simp only [Nat.zero_add]
  exact (List.sublist_append_left ..).trans (List.sublist_append_right ..)

theorem proper (p : Fin n → R4) (S : Finset (Fin n)) (w l : List (Fin n)) (hn : w.Nodup) (hs : w.toFinset=S)
    (hr : TreeWardTheorem.InternalChannelsRegular p S) (hsub : l.Sublist w)
    (h₂ : 2≤l.length) (hlt : l.length<w.length) : massSq (P p l)≠0 := by
  have hnl := hn.sublist hsub
  have h₁ : l.toFinset ⊆ S := by rw [←hs]; intro i hi; exact List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hi))
  have H := hr l.toFinset h₁ (by rwa [List.toFinset_card_of_nodup hnl]) (by rwa [←hs,List.toFinset_card_of_nodup hnl,List.toFinset_card_of_nodup hn])
  have hp : P p l=TreePartitions.subsetMomentum p l.toFinset := (List.sum_toFinset p hnl).symm
  rw [hp,massSq]; exact_mod_cast H

structure Order (a r : Fin n) (w : List (Fin n)) (k : ℕ) : Prop where
  len : w.length=k+1
  unique : (a::w).Nodup
  support : (a::w).toFinset=Finset.univ.erase r

theorem conserved (p : Fin n → R4) (hc : ∑ i,p i=0) {a r : Fin n} {w k} (o : Order a r w k)
    (f : ℕ → Fin n) (hf : OrderedDiagramSets.segment f 0 (k+1)=w) :
    p a+momentum (p ∘ f) 0 (k+1)= -p r := by
  have he := List.sum_toFinset p o.unique
  rw [o.support,List.map_cons,List.sum_cons] at he
  rw [←P_segment,hf]; change p a+(List.map p w).sum=_
  rw [←he]; have hh := Finset.sum_erase_add (s:=Finset.univ) p (Finset.mem_univ r); rw [hc] at hh
  exact eq_neg_of_add_eq_zero_left hh

theorem regular (p : Fin n → R4) {a r : Fin n} {w k} (o : Order a r w k)
    (reg : TreeWardTheorem.InternalChannelsRegular p (Finset.univ.erase r))
    (f : ℕ → Fin n) (hf : OrderedDiagramSets.segment f 0 (k+1)=w) :
    (∀ b j,0<j → b+j≤k → massSq (momentum (p ∘ f) b (j+1))≠0) ∧
    (∀ j<k,massSq (p a+momentum (p ∘ f) 0 (j+1))≠0) := by
  constructor
  · intro b j hj hb; rw [←P_segment]; apply proper p _ _ _ o.unique o.support reg
    · apply List.Sublist.cons; rw [←hf]; exact subword _ _ _ _ (by omega)
    · simp; omega
    · simp [o.len]; omega
  · intro j hj
    change massSq (p a+momentum (p ∘ f) 0 (j+1))≠0
    rw [←P_segment]
    change massSq (P p (a::OrderedDiagramSets.segment f 0 (j+1)))≠0
    apply proper p _ _ _ o.unique o.support reg
    · apply List.Sublist.cons_cons; rw [←hf]; exact subword _ _ _ _ (by omega)
    · simp
    · simp [o.len]; omega

end Color.MHVOrderKinematics
