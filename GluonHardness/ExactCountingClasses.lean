import Complexity.Computability.Complexity.CookLevin.Counting
import Complexity.Computability.Complexity.Classes.SharpP.PolyTime
import Complexity.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Complexity.Foundations.Data.BitString.WordCount

/-! Native exact natural-valued FP and FBPP interfaces. Outputs are binary
naturals; FBPP succeeds on the entire exact output, not on individual bits.
Parsimonious reductions preserve these classes using polynomial fair-tape
padding. These are generic class facts, not physical counting hardness. -/
noncomputable section
namespace SourceCountingReduction.ExactCountingClasses
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM Finset
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable

 def FP {α : Type} (enc : α↪List Bool) : Set (α→Nat) :=
  {f | ComputableInPolyTime f enc encNat}

 def FBPP {α : Type} (enc : α↪List Bool) : Set (α→Nat) :=
  {f | ∃(p : Polynomial Nat) (M : α×List Bool→Nat),
    ComputableInPolyTime M (encPair enc encBits) encNat ∧
    ∀a,2*2^(p.eval (enc a).length)≤3*(univ.filter
      (fun tape : Fin (p.eval (enc a).length)→Bool=>M (a,List.ofFn tape)=f a)).card}

 theorem FP_subset_SharpP {α : Type} (enc : α↪List Bool) : FP enc⊆SharpP enc := by
  intro f hf
  exact mem_SharpP_of_polyTime hf

 theorem FP_subset_FBPP {α : Type} (enc : α↪List Bool) : FP enc⊆FBPP enc := by
  intro f hf
  refine ⟨0,fun z=>f z.1,hf.comp (.fst enc encBits),?_⟩
  intro a
  simp only [filter_true,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  omega

 theorem parsimonious_mem_FP {α β : Type} {encA : α↪List Bool} {encB : β↪List Bool}
    {f : α→Nat} {g : β→Nat} (hfg : ParsimoniousReducible encA encB f g)
    (hg : g∈FP encB) : f∈FP encA := by
  obtain ⟨r,hr,he⟩ := hfg
  change ComputableInPolyTime f encA encNat
  rw [show f=g∘r from funext he]
  exact hg.comp hr

 theorem padded_success {k K : Nat} (hK : k≤K) (P : List Bool→Prop)
    (hP : 2*2^k≤3*(univ.filter (fun t : Fin k→Bool=>P (List.ofFn t))).card) :
    2*2^K≤3*(univ.filter (fun t : Fin K→Bool=>P ((List.ofFn t).take k))).card := by
  rw [Cslib.BitString.card_filter_take hK P]
  have hh := Nat.mul_le_mul_left (2^(K-k)) hP
  have he : 2^K=2^(K-k)*2^k := by rw [←pow_add,Nat.sub_add_cancel hK]
  rw [he]
  nlinarith

/-- An executed polynomial-time coin-count function can be replaced by a
polynomial of the encoded input length without changing success probability. -/
 theorem mem_FBPP_of_variable_budget {α : Type} (enc : α↪List Bool)
    (f : α→Nat) (coins : α→Nat) (M : α×List Bool→Nat)
    (hc : ComputableInPolyTime coins enc encUnary)
    (hM : ComputableInPolyTime M (encPair enc encBits) encNat)
    (hgood : ∀a,2*2^(coins a)≤3*(univ.filter
      (fun tape : Fin (coins a)→Bool=>M (a,List.ofFn tape)=f a)).card) : f∈FBPP enc := by
  obtain ⟨q,hq⟩ := hc.polyBounded.exists_polynomial
  let N : α×List Bool→Nat := fun z=>M (z.1,z.2.take (coins z.1))
  have hN : ComputableInPolyTime N (encPair enc encBits) encNat := by
    have hc' := hc.comp (ComputableInPolyTime.fst enc encBits)
    exact hM.comp (by fun_prop)
  refine ⟨q,N,hN,?_⟩
  intro a
  have hh := padded_success (hq a) (fun bits=>M (a,bits)=f a) (by
    convert hgood a using 2
    congr 1
    ext tape
    simp only [mem_filter,mem_univ,true_and])
  convert hh using 2
  congr 1
  ext tape
  simp only [mem_filter,mem_univ,true_and,N]

 theorem parsimonious_mem_FBPP {α β : Type} {encA : α↪List Bool} {encB : β↪List Bool}
    {f : α→Nat} {g : β→Nat} (hfg : ParsimoniousReducible encA encB f g)
    (hg : g∈FBPP encB) : f∈FBPP encA := by
  obtain ⟨r,hr,he⟩ := hfg
  obtain ⟨p,M,hM,hgood⟩ := hg
  let coins : α→Nat := fun a=>p.eval (encB (r a)).length
  have hc : ComputableInPolyTime coins encA encUnary :=
    (ComputableInPolyTime.unary_eval p).comp ((ComputableInPolyTime.encoding_length encB).comp hr)
  obtain ⟨q,hq⟩ := hc.polyBounded.exists_polynomial
  let N : α×List Bool→Nat := fun z=>M (r z.1,z.2.take (coins z.1))
  have hN : ComputableInPolyTime N (encPair encA encBits) encNat := by
    have hr' := hr.comp (ComputableInPolyTime.fst encA encBits)
    have hc' := hc.comp (ComputableInPolyTime.fst encA encBits)
    exact hM.comp (hr'.pair (by fun_prop))
  refine ⟨q,N,hN,?_⟩
  intro a
  have hh := padded_success (hq a) (fun bits=>M (r a,bits)=g (r a)) (by
    convert hgood (r a) using 2
    congr 1
    ext tape
    simp only [mem_filter,mem_univ,true_and])
  convert hh using 2
  congr 1
  ext tape
  simp only [mem_filter,mem_univ,true_and,N,he a]

 theorem SharpP_subset_FP_of_SharpSAT (h : ComputableInPolyTime SharpSAT encCNF encNat)
    {α : Type} (enc : α↪List Bool) : SharpP enc⊆FP enc := by
  intro f hf
  exact parsimonious_mem_FP (CookLevin.SharpSAT_sharpPHard enc f hf) h

 theorem SharpP_native_program_of_SharpSAT (h : ComputableInPolyTime SharpSAT encCNF encNat)
    {α : Type} (enc : α↪List Bool) (f : α→Nat) (hf : f∈SharpP enc) :
    ComputableInPolyTime f enc encNat := SharpP_subset_FP_of_SharpSAT h enc hf

 theorem FP_eq_SharpP_of_SharpSAT (h : ComputableInPolyTime SharpSAT encCNF encNat)
    {α : Type} (enc : α↪List Bool) : FP enc=SharpP enc :=
  Set.Subset.antisymm (FP_subset_SharpP enc) (SharpP_subset_FP_of_SharpSAT h enc)

 theorem SharpP_subset_FBPP_of_SharpSAT (h : SharpSAT∈FBPP encCNF)
    {α : Type} (enc : α↪List Bool) : SharpP enc⊆FBPP enc := by
  intro f hf
  exact parsimonious_mem_FBPP (CookLevin.SharpSAT_sharpPHard enc f hf) h

 theorem SharpP_native_randomized_program_of_SharpSAT (h : SharpSAT∈FBPP encCNF)
    {α : Type} (enc : α↪List Bool) (f : α→Nat) (hf : f∈SharpP enc) :
    ∃(p : Polynomial Nat) (M : α×List Bool→Nat),
      ComputableInPolyTime M (encPair enc encBits) encNat ∧
      ∀a,2*2^(p.eval (enc a).length)≤3*(univ.filter
        (fun tape : Fin (p.eval (enc a).length)→Bool=>M (a,List.ofFn tape)=f a)).card :=
  SharpP_subset_FBPP_of_SharpSAT h enc hf

#print axioms FP_eq_SharpP_of_SharpSAT
#print axioms SharpP_subset_FBPP_of_SharpSAT
#print axioms SharpP_native_randomized_program_of_SharpSAT
end SourceCountingReduction.ExactCountingClasses
