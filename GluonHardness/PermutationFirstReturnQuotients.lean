import GluonHardness.PermutationFirstReturn

noncomputable section
namespace PermutationFirstReturn
open Equiv CombinatorialMap.EdgeInsertion
variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev Cycles (σ : Perm α) := Quotient (Perm.SameCycle.setoid σ)
abbrev Active (σ : Perm α) (S : Finset α) (q : Cycles σ) : Prop :=
  ∃ x : S,Quotient.mk _ x.val=q
abbrev Inactive (σ : Perm α) (S : Finset α) := {q : Cycles σ // ¬Active σ S q}

instance inactiveFintype (σ : Perm α) (S : Finset α) : Fintype (Inactive σ S) := Fintype.ofFinite _

def includeCycle (σ : Perm α) (S : Finset α) : Cycles (restrict σ S) → Cycles σ :=
  Quotient.map Subtype.val (fun x y h => (sameCycle_iff σ S x y).mp h)

theorem includeCycle_injective (σ : Perm α) (S : Finset α) : Function.Injective (includeCycle σ S) := by
  intro x y
  induction x using Quotient.ind with
  | _ x =>
    induction y using Quotient.ind with
    | _ y =>
      intro he
      exact Quotient.sound ((sameCycle_iff σ S x y).mpr (Quotient.exact he))

def activeMap (σ : Perm α) (S : Finset α) (q : Cycles (restrict σ S)) :
    {q : Cycles σ // Active σ S q} := ⟨includeCycle σ S q,by
      induction q using Quotient.ind with
      | _ x => exact ⟨x,rfl⟩⟩

def activeEquiv (σ : Perm α) (S : Finset α) :
    Cycles (restrict σ S) ≃ {q : Cycles σ // Active σ S q} :=
  Equiv.ofBijective (activeMap σ S) ⟨by
    intro x y h
    exact includeCycle_injective σ S (congrArg Subtype.val h),by
    rintro ⟨q,⟨x,hx⟩⟩
    exact ⟨Quotient.mk _ x,Subtype.ext hx⟩⟩

def cycleEquiv (σ : Perm α) (S : Finset α) :
    Cycles σ ≃ Cycles (restrict σ S) ⊕ Inactive σ S := by
  classical
  exact (Equiv.sumCompl (Active σ S)).symm.trans
    (Equiv.sumCongr (activeEquiv σ S).symm (Equiv.refl _))

@[simp] theorem cycleEquiv_inverse_inl (σ : Perm α) (S : Finset α) (q : Cycles (restrict σ S)) :
    (cycleEquiv σ S).symm (.inl q)=includeCycle σ S q := rfl
@[simp] theorem cycleEquiv_inverse_inr (σ : Perm α) (S : Finset α) (q : Inactive σ S) :
    (cycleEquiv σ S).symm (.inr q)=q.val := rfl

theorem cycleEquiv_selected (σ : Perm α) (S : Finset α) (x : S) :
    cycleEquiv σ S (Quotient.mk _ x.val)=.inl (Quotient.mk _ x) := by
  apply (cycleEquiv σ S).symm.injective
  rw [Equiv.symm_apply_apply,cycleEquiv_inverse_inl]
  rfl

theorem cycle_count (σ : Perm α) (S : Finset α) :
    orbitCount σ=orbitCount (restrict σ S)+Fintype.card (Inactive σ S) := by
  classical
  simpa only [Fintype.card_sum, orbitCount, Cycles] using Fintype.card_congr (cycleEquiv σ S)

omit [Fintype α] [DecidableEq α] in
theorem active_mk_iff (σ : Perm α) (S : Finset α) (d : α) :
    Active σ S (Quotient.mk _ d) ↔ ∃ x∈S,σ.SameCycle x d := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x.val,x.property,Quotient.exact hx⟩
  · rintro ⟨x,hx,hc⟩
    exact ⟨⟨x,hx⟩,Quotient.sound hc⟩

#print axioms cycleEquiv
#print axioms cycle_count
end PermutationFirstReturn
