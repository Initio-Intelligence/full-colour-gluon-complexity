import GluonHardness.ExactCountingClasses

/-! Native input-dependent output postprocessing for exact counting programs.
A single whole-output success event is preserved; this does not combine the
success events of several separately randomized counting calls. -/
namespace SourceCountingReduction.ExactCountingPostprocess
open Cslib.Complexity Turing.MultiTapeTM ExactCountingClasses Finset
set_option maxHeartbeats 1000000

def run {α : Type} (H : α×Nat→Nat) (M : α×List Bool→Nat) (z : α×List Bool) : Nat := H (z.1,M z)

theorem run_polytime {α : Type} (enc : α↪List Bool) (H : α×Nat→Nat) (M : α×List Bool→Nat)
    (hH : ComputableInPolyTime H (encPair enc encNat) encNat)
    (hM : ComputableInPolyTime M (encPair enc encBits) encNat) :
    ComputableInPolyTime (run H M) (encPair enc encBits) encNat :=
  hH.comp ((ComputableInPolyTime.fst enc encBits).prod hM)

noncomputable section
attribute [local instance] Classical.propDecidable

theorem mem_FP {α : Type} (enc : α↪List Bool) (H : α×Nat→Nat)
    (hH : ComputableInPolyTime H (encPair enc encNat) encNat) (f : α→Nat) (hf : f∈FP enc) :
    (fun a=>H (a,f a))∈FP enc := hH.comp (ComputableInPolyTime.id'.prod hf)

theorem mem_FBPP {α : Type} (enc : α↪List Bool) (H : α×Nat→Nat)
    (hH : ComputableInPolyTime H (encPair enc encNat) encNat) (f : α→Nat) (hf : f∈FBPP enc) :
    (fun a=>H (a,f a))∈FBPP enc := by
  obtain ⟨p,M,hM,hgood⟩ := hf
  refine ⟨p,run H M,run_polytime enc H M hH hM,?_⟩
  intro a
  apply (hgood a).trans
  apply Nat.mul_le_mul_left 3
  apply Finset.card_le_card
  intro tape ht
  simp only [mem_filter,mem_univ,true_and] at ht ⊢
  exact congrArg (fun n=>H (a,n)) ht

theorem mem_FP_of_correct {α : Type} (enc : α↪List Bool) (H : α×Nat→Nat)
    (hH : ComputableInPolyTime H (encPair enc encNat) encNat) (f g : α→Nat)
    (hf : f∈FP enc) (he : ∀a,H (a,f a)=g a) : g∈FP enc := by
  have hh := mem_FP enc H hH f hf
  rwa [show (fun a=>H (a,f a))=g from funext he] at hh

theorem mem_FBPP_of_correct {α : Type} (enc : α↪List Bool) (H : α×Nat→Nat)
    (hH : ComputableInPolyTime H (encPair enc encNat) encNat) (f g : α→Nat)
    (hf : f∈FBPP enc) (he : ∀a,H (a,f a)=g a) : g∈FBPP enc := by
  have hh := mem_FBPP enc H hH f hf
  rwa [show (fun a=>H (a,f a))=g from funext he] at hh

#print axioms mem_FP_of_correct
#print axioms mem_FBPP_of_correct
end
end SourceCountingReduction.ExactCountingPostprocess
