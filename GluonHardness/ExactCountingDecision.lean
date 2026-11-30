import GluonHardness.ExactCountingClasses
import Complexity.Computability.Complexity.CookLevin.Completeness
import Complexity.Computability.Complexity.Classes.BPP.Reduction
import Complexity.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! Decision consequences of exact full-output counting. Positivity is tested
on the binary natural output in native polynomial time. -/
namespace SourceCountingReduction.ExactCountingDecision
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM Finset
set_option maxHeartbeats 1000000

theorem positive_mem_P {α : Type} (enc : α↪List Bool) (f : α→Nat)
    (hf : ComputableInPolyTime f enc encNat) : {a | 0<f a}∈P enc := by
  refine ⟨fun a=>decide (0<f a),ComputableInPolyTime.binary_lt' (.const 0) hf,?_⟩
  intro a
  simp

noncomputable section
attribute [local instance] Classical.propDecidable

theorem positive_mem_BPP {α : Type} (enc : α↪List Bool) (f : α→Nat)
    (hf : f∈ExactCountingClasses.FBPP enc) : {a | 0<f a}∈BPP enc := by
  obtain ⟨p,M,hM,hgood⟩ := hf
  let V : α×List Bool→Bool := fun z=>decide (0<M z)
  have hV : ComputableInPolyTime V (encPair enc encBits) encBool :=
    ComputableInPolyTime.binary_lt' (.const 0) hM
  have hs (a : α) : BoundedErrorAt enc p V a (decide (0<f a)) := by
    apply (hgood a).trans
    apply Nat.mul_le_mul_left 3
    apply Finset.card_le_card
    intro tape ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    exact congrArg (fun n=>decide (0<n)) (Finset.mem_filter.mp ht).2
  refine ⟨p,V,hV,?_⟩
  intro a
  constructor
  · intro ha
    have hb : decide (0<f a)=true := decide_eq_true ha
    exact hb ▸ hs a
  · intro ha
    have hb : decide (0<f a)=false := decide_eq_false ha
    exact hb ▸ hs a

theorem SAT_mem_P_of_SharpSAT (hf : ComputableInPolyTime SharpSAT encCNF encNat) : SAT∈P encCNF := by
  have he : {φ | 0<SharpSAT φ}=SAT := Set.ext (fun _=>SharpSAT.mem_SAT_iff.symm)
  rw [←he]
  exact positive_mem_P encCNF SharpSAT hf

theorem SAT_mem_BPP_of_SharpSAT (hf : SharpSAT∈ExactCountingClasses.FBPP encCNF) : SAT∈BPP encCNF := by
  have he : {φ | 0<SharpSAT φ}=SAT := Set.ext (fun _=>SharpSAT.mem_SAT_iff.symm)
  rw [←he]
  exact positive_mem_BPP encCNF SharpSAT hf

theorem P_eq_NP_of_SharpSAT (hf : ComputableInPolyTime SharpSAT encCNF encNat)
    {α : Type} (enc : α↪List Bool) : P enc=NP enc :=
  CookLevin.SAT_npComplete.P_eq_NP_of_mem_P (SAT_mem_P_of_SharpSAT hf) enc

theorem NP_subset_BPP_of_SharpSAT (hf : SharpSAT∈ExactCountingClasses.FBPP encCNF)
    {α : Type} (enc : α↪List Bool) : NP enc⊆BPP enc := by
  intro A hA
  exact (CookLevin.SAT_npComplete.2 enc A hA).mem_BPP (SAT_mem_BPP_of_SharpSAT hf)

end
#print axioms P_eq_NP_of_SharpSAT
#print axioms NP_subset_BPP_of_SharpSAT
end SourceCountingReduction.ExactCountingDecision
