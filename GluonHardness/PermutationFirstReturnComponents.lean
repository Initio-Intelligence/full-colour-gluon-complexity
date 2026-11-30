import GluonHardness.PermutationFirstReturnQuotients

noncomputable section
namespace PermutationFirstReturn
open Equiv CoalitionRibbonSplice
variable {α : Type*} [Fintype α] [DecidableEq α]

def cycleComponent (σ τ : Perm α) : Cycles σ → PairComponents σ τ :=
  VariableSubdivision.invariantMap σ (pairMk σ τ) (fun d => (pair_rotation σ τ d).symm)

def componentInclude (σ τ : Perm α) (S : Finset α) (τS : Perm S)
    (hτ : ∀ x : S,(τS x).val=τ x.val) :
    PairComponents (restrict σ S) τS → PairComponents σ τ :=
  Quot.lift (fun x => pairMk σ τ x.val) (by
    intro x y he
    rcases he with rfl | rfl
    · exact congrArg (cycleComponent σ τ) (Quotient.sound (step_sameCycle σ S x))
    · rw [hτ]
      exact pair_edge σ τ _)

def componentCycleLabel (σ : Perm α) (S : Finset α) (τS : Perm S) (q : Cycles σ) :
    PairComponents (restrict σ S) τS ⊕ Inactive σ S :=
  Sum.map (cycleComponent (restrict σ S) τS) id (cycleEquiv σ S q)

def componentLabel (σ : Perm α) (S : Finset α) (τS : Perm S) (d : α) :
    PairComponents (restrict σ S) τS ⊕ Inactive σ S :=
  componentCycleLabel σ S τS (Quotient.mk _ d)

theorem componentLabel_selected (σ : Perm α) (S : Finset α) (τS : Perm S) (x : S) :
    componentLabel σ S τS x.val=.inl (pairMk (restrict σ S) τS x) := by
  unfold componentLabel componentCycleLabel
  rw [cycleEquiv_selected]
  rfl

theorem componentLabel_rotation (σ : Perm α) (S : Finset α) (τS : Perm S) (d : α) :
    componentLabel σ S τS (σ d)=componentLabel σ S τS d := by
  apply congrArg (componentCycleLabel σ S τS)
  exact Quotient.sound (Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl _ _))

theorem componentLabel_edge (σ τ : Perm α) (S : Finset α) (τS : Perm S)
    (hτ : ∀ x : S,(τS x).val=τ x.val) (hfix : ∀ x,x∉S → τ x=x) (d : α) :
    componentLabel σ S τS (τ d)=componentLabel σ S τS d := by
  by_cases hd : d∈S
  · let x : S := ⟨d,hd⟩
    change componentLabel σ S τS (τ x.val)=componentLabel σ S τS x.val
    rw [← hτ x,componentLabel_selected,componentLabel_selected]
    exact congrArg Sum.inl (pair_edge (restrict σ S) τS x).symm
  · rw [hfix d hd]

def componentMap (σ τ : Perm α) (S : Finset α) (τS : Perm S)
    (hτ : ∀ x : S,(τS x).val=τ x.val) (hfix : ∀ x,x∉S → τ x=x) :
    PairComponents σ τ → PairComponents (restrict σ S) τS ⊕ Inactive σ S :=
  Quot.lift (componentLabel σ S τS) (by
    intro x y he
    rcases he with rfl | rfl
    · exact (componentLabel_rotation σ S τS x).symm
    · exact (componentLabel_edge σ τ S τS hτ hfix x).symm)

def componentAssemble (σ τ : Perm α) (S : Finset α) (τS : Perm S)
    (hτ : ∀ x : S,(τS x).val=τ x.val) :
    PairComponents (restrict σ S) τS ⊕ Inactive σ S → PairComponents σ τ :=
  Sum.elim (componentInclude σ τ S τS hτ) (fun q => cycleComponent σ τ q.val)

theorem include_cycleComponent (σ τ : Perm α) (S : Finset α) (τS : Perm S)
    (hτ : ∀ x : S,(τS x).val=τ x.val) (q : Cycles (restrict σ S)) :
    componentInclude σ τ S τS hτ (cycleComponent (restrict σ S) τS q)=
      cycleComponent σ τ (includeCycle σ S q) := by
  induction q using Quotient.ind with | _ x => rfl

theorem assemble_cycleLabel (σ τ : Perm α) (S : Finset α) (τS : Perm S)
    (hτ : ∀ x : S,(τS x).val=τ x.val) (q : Cycles σ) :
    componentAssemble σ τ S τS hτ (componentCycleLabel σ S τS q)=cycleComponent σ τ q := by
  obtain ⟨q,rfl⟩ := (cycleEquiv σ S).symm.surjective q
  unfold componentCycleLabel
  rw [Equiv.apply_symm_apply]
  rcases q with q | q
  · change componentInclude σ τ S τS hτ (cycleComponent (restrict σ S) τS q)=_
    rw [include_cycleComponent,cycleEquiv_inverse_inl]
  · rfl

theorem map_cycleComponent (σ τ : Perm α) (S : Finset α) (τS : Perm S)
    (hτ : ∀ x : S,(τS x).val=τ x.val) (hfix : ∀ x,x∉S → τ x=x) (q : Cycles σ) :
    componentMap σ τ S τS hτ hfix (cycleComponent σ τ q)=componentCycleLabel σ S τS q := by
  induction q using Quotient.ind with | _ x => rfl

def componentEquiv (σ τ : Perm α) (S : Finset α) (τS : Perm S)
    (hτ : ∀ x : S,(τS x).val=τ x.val) (hfix : ∀ x,x∉S → τ x=x) :
    PairComponents σ τ ≃ PairComponents (restrict σ S) τS ⊕ Inactive σ S where
  toFun := componentMap σ τ S τS hτ hfix
  invFun := componentAssemble σ τ S τS hτ
  left_inv q := by
    induction q using Quot.ind with
    | mk d => exact assemble_cycleLabel σ τ S τS hτ (Quotient.mk _ d)
  right_inv q := by
    rcases q with q | q
    · induction q using Quot.ind with
      | mk x => exact componentLabel_selected σ S τS x
    · change componentMap σ τ S τS hτ hfix (cycleComponent σ τ q.val)=.inr q
      rw [map_cycleComponent]
      change Sum.map _ _ (cycleEquiv σ S q.val)=_
      rw [← cycleEquiv_inverse_inr σ S q,Equiv.apply_symm_apply]
      rfl

theorem component_count (σ τ : Perm α) (S : Finset α) (τS : Perm S)
    (hτ : ∀ x : S,(τS x).val=τ x.val) (hfix : ∀ x,x∉S → τ x=x) :
    Fintype.card (PairComponents σ τ)=
      Fintype.card (PairComponents (restrict σ S) τS)+Fintype.card (Inactive σ S) := by
  simpa only [Fintype.card_sum] using Fintype.card_congr (componentEquiv σ τ S τS hτ hfix)

#print axioms componentEquiv
#print axioms component_count
end PermutationFirstReturn
