import GluonHardness.ExactOneToOrdinarySAT
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! Finite occurrence-cycle independent-set reduction kernel.
The concrete CNF occurrence compiler supplies the data and cycle proofs separately. -/
noncomputable section
namespace SourceCountingReduction.CNFIndependentKernel
open scoped BigOperators

structure Data (O C : Nat) where
  clause : Fin O → Fin C
  var : Fin O → Nat
  sign : Fin O → Bool
  next : Equiv.Perm (Fin O)
  variable_next : ∀ o,var (next o)=var o
  same_variable_cycle : ∀ o p,var o=var p → next.SameCycle o p

abbrev Vertex (O : Nat) := (Fin O × Bool) ⊕ Fin O

def Independent {O C : Nat} (D : Data O C) (s : Vertex O → Bool) : Prop :=
  (∀ o,¬(s (.inl (o,false))=true ∧ s (.inl (o,true))=true)) ∧
  (∀ o,¬(s (.inl (o,true))=true ∧ s (.inl (D.next o,false))=true)) ∧
  (∀ o p,o≠p → D.clause o=D.clause p → ¬(s (.inr o)=true ∧ s (.inr p)=true)) ∧
  (∀ o,¬(s (.inr o)=true ∧ s (.inl (o,!D.sign o))=true))

abbrev SelectedVars {O : Nat} (s : Vertex O → Bool) := {p : Fin O × Bool // s (.inl p)=true}
abbrev SelectedClauses {O : Nat} (s : Vertex O → Bool) := {o : Fin O // s (.inr o)=true}
def size {O : Nat} (s : Vertex O → Bool) : Nat :=
  Fintype.card (SelectedVars s)+Fintype.card (SelectedClauses s)

def Satisfiable {O C : Nat} (D : Data O C) : Prop :=
  ∃ σ : Nat → Bool,∀ c : Fin C,∃ o,D.clause o=c ∧ σ (D.var o)=D.sign o

theorem variable_projection_injective {O C : Nat} (D : Data O C) (s : Vertex O → Bool)
    (hs : Independent D s) : Function.Injective (fun p : SelectedVars s => p.val.1) := by
  rintro ⟨⟨o,b⟩,hb⟩ ⟨⟨p,d⟩,hd⟩ h
  dsimp only at h
  subst p
  apply Subtype.ext
  cases b <;> cases d
  · rfl
  · exact False.elim (hs.1 o ⟨hb,hd⟩)
  · exact False.elim (hs.1 o ⟨hd,hb⟩)
  · rfl

theorem clause_projection_injective {O C : Nat} (D : Data O C) (s : Vertex O → Bool)
    (hs : Independent D s) : Function.Injective (fun p : SelectedClauses s => D.clause p.val) := by
  intro o p h
  apply Subtype.ext
  by_contra hn
  exact hs.2.2.1 o.val p.val hn h ⟨o.property,p.property⟩

theorem size_le {O C : Nat} (D : Data O C) (s : Vertex O → Bool) (hs : Independent D s) :
    size s≤O+C := by
  have hv := Fintype.card_le_of_injective _ (variable_projection_injective D s hs)
  have hc := Fintype.card_le_of_injective _ (clause_projection_injective D s hs)
  simp only [Fintype.card_fin] at hv hc
  exact Nat.add_le_add hv hc

theorem saturated {O C : Nat} (D : Data O C) (s : Vertex O → Bool)
    (hs : Independent D s) (hk : O+C≤size s) :
    (∀ o,∃ b,s (.inl (o,b))=true) ∧ (∀ c,∃ o,D.clause o=c ∧ s (.inr o)=true) := by
  have hv := Fintype.card_le_of_injective _ (variable_projection_injective D s hs)
  have hc := Fintype.card_le_of_injective _ (clause_projection_injective D s hs)
  simp only [Fintype.card_fin] at hv hc
  have ev : Fintype.card (SelectedVars s)=Fintype.card (Fin O) := by
    simp only [Fintype.card_fin]; unfold size at hk; omega
  have ec : Fintype.card (SelectedClauses s)=Fintype.card (Fin C) := by
    simp only [Fintype.card_fin]; unfold size at hk; omega
  have sv := ((Fintype.bijective_iff_injective_and_card (fun p : SelectedVars s => p.val.1)).mpr
    ⟨variable_projection_injective D s hs,ev⟩).surjective
  have sc := ((Fintype.bijective_iff_injective_and_card (fun p : SelectedClauses s => D.clause p.val)).mpr
    ⟨clause_projection_injective D s hs,ec⟩).surjective
  constructor
  · intro o
    obtain ⟨⟨⟨p,b⟩,hb⟩,h⟩ := sv o
    dsimp only at h
    subst p
    exact ⟨b,hb⟩
  · intro c
    obtain ⟨o,ho⟩ := sc c
    exact ⟨o.val,ho,o.property⟩

theorem sameCycle_bool {α : Type} [Finite α] (π : Equiv.Perm α) (f : α → Bool)
    (h : ∀ a,f a=true → f (π a)=true) (a b : α) (hab : π.SameCycle a b) : f a=f b := by
  have forward (x y : α) (hxy : π.SameCycle x y) (hx : f x=true) : f y=true := by
    obtain ⟨k,rfl⟩ := hxy.exists_nat_pow_eq
    clear hxy
    induction k with
    | zero => exact hx
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact h _ ih
  cases ha : f a <;> cases hb : f b <;> simp_all [forward a b hab,forward b a hab.symm]

theorem saturated_satisfiable {O C : Nat} (D : Data O C) (s : Vertex O → Bool)
    (hs : Independent D s) (hk : O+C≤size s) : Satisfiable D := by
  classical
  obtain ⟨hv,hc⟩ := saturated D s hs hk
  have hn (o : Fin O) (ho : s (.inl (o,true))=true) : s (.inl (D.next o,true))=true := by
    obtain ⟨b,hb⟩ := hv (D.next o)
    cases b
    · exact False.elim (hs.2.1 o ⟨ho,hb⟩)
    · exact hb
  have he (o p : Fin O) (h : D.var o=D.var p) :
      s (.inl (o,true))=s (.inl (p,true)) :=
    sameCycle_bool D.next (fun o => s (.inl (o,true))) hn o p (D.same_variable_cycle o p h)
  let σ : Nat → Bool := fun x => decide (∃ o,D.var o=x ∧ s (.inl (o,true))=true)
  have hσ (o : Fin O) : σ (D.var o)=s (.inl (o,true)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [σ,decide_eq_true_eq]
    constructor
    · rintro ⟨p,hp,hpt⟩
      exact (he p o hp).symm.trans hpt
    · intro ho
      exact ⟨o,rfl,ho⟩
  refine ⟨σ,?_⟩
  intro c
  obtain ⟨o,ho,hso⟩ := hc c
  refine ⟨o,ho,?_⟩
  rw [hσ]
  cases hp : D.sign o
  · have hn : s (.inl (o,true))≠true := fun h => hs.2.2.2 o ⟨hso,by simpa [hp] using h⟩
    exact Bool.eq_false_iff.mpr hn
  · obtain ⟨b,hb⟩ := hv o
    cases b
    · exact False.elim (hs.2.2.2 o ⟨hso,by simpa [hp] using hb⟩)
    · exact hb

def modelSelection {O C : Nat} (D : Data O C) (σ : Nat → Bool) (choose : Fin C → Fin O) :
    Vertex O → Bool := Sum.elim (fun ob => ob.2==σ (D.var ob.1))
      (fun o => decide (choose (D.clause o)=o))

theorem model_independent {O C : Nat} (D : Data O C) (σ : Nat → Bool) (choose : Fin C → Fin O)
    (_hc : ∀ c,D.clause (choose c)=c) (ht : ∀ c,σ (D.var (choose c))=D.sign (choose c)) :
    Independent D (modelSelection D σ choose) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro o
    simp only [modelSelection,Sum.elim_inl,beq_iff_eq]
    exact fun h => Bool.false_ne_true (h.1.trans h.2.symm)
  · intro o
    simp only [modelSelection,Sum.elim_inl,beq_iff_eq,D.variable_next]
    exact fun h => Bool.false_ne_true (h.2.trans h.1.symm)
  · intro o p hne he
    simp only [modelSelection,Sum.elim_inr,decide_eq_true_eq]
    intro h
    exact hne (h.1.symm.trans ((congrArg choose he).trans h.2))
  · intro o
    simp only [modelSelection,Sum.elim_inr,Sum.elim_inl,decide_eq_true_eq,beq_iff_eq]
    rintro ⟨ho,hb⟩
    have h := ht (D.clause o)
    rw [ho] at h
    rw [h] at hb
    cases D.sign o <;> simp_all

def modelVarsEquiv {O C : Nat} (D : Data O C) (σ : Nat → Bool) (choose : Fin C → Fin O) :
    SelectedVars (modelSelection D σ choose) ≃ Fin O where
  toFun p := p.val.1
  invFun o := ⟨(o,σ (D.var o)),by simp [modelSelection]⟩
  left_inv p := by
    apply Subtype.ext
    rcases p with ⟨⟨o,b⟩,hp⟩
    simp only [modelSelection,Sum.elim_inl,beq_iff_eq] at hp
    exact Prod.ext rfl hp.symm
  right_inv o := rfl

def modelClausesEquiv {O C : Nat} (D : Data O C) (σ : Nat → Bool) (choose : Fin C → Fin O)
    (hc : ∀ c,D.clause (choose c)=c) :
    SelectedClauses (modelSelection D σ choose) ≃ Fin C where
  toFun p := D.clause p.val
  invFun c := ⟨choose c,by simp [modelSelection,hc]⟩
  left_inv p := by
    apply Subtype.ext
    exact of_decide_eq_true p.property
  right_inv c := hc c

theorem model_size {O C : Nat} (D : Data O C) (σ : Nat → Bool) (choose : Fin C → Fin O)
    (hc : ∀ c,D.clause (choose c)=c) : size (modelSelection D σ choose)=O+C := by
  unfold size
  rw [Fintype.card_congr (modelVarsEquiv D σ choose),
    Fintype.card_congr (modelClausesEquiv D σ choose hc)]
  simp

theorem threshold_equivalence {O C : Nat} (D : Data O C) :
    (∃ s,Independent D s ∧ O+C≤size s) ↔ Satisfiable D := by
  constructor
  · rintro ⟨s,hs,hk⟩
    exact saturated_satisfiable D s hs hk
  · rintro ⟨σ,hσ⟩
    choose choose hc ht using hσ
    refine ⟨modelSelection D σ choose,model_independent D σ choose hc ht,?_⟩
    rw [model_size D σ choose hc]

#print axioms size_le
#print axioms saturated
#print axioms sameCycle_bool
#print axioms saturated_satisfiable
#print axioms model_independent
#print axioms model_size
#print axioms threshold_equivalence
end SourceCountingReduction.CNFIndependentKernel
