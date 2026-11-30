import GluonHardness.CNFIndependentKernel

/-! Exact finite parametrization of saturated occurrence-graph independent sets.
Clause witnesses are positions, so repeated literals retain their multiplicity. -/
noncomputable section
namespace SourceCountingReduction.CNFIndependentCounting
open CNFIndependentKernel
open scoped BigOperators
variable {O C : Nat} (D : Data O C)

abbrev Assignment := {τ : Fin O → Bool // ∀o p,D.var o=D.var p → τ o=τ p}
abbrev Choices (τ : Assignment D) := (c : Fin C) → {o : Fin O // D.clause o=c ∧ τ.val o=D.sign o}
abbrev Witness := Σ τ : Assignment D,Choices D τ
abbrev Saturated := {s : Vertex O → Bool // Independent D s ∧ size s=O+C}

instance assignmentFintype : Fintype (Assignment D) := Fintype.ofFinite _
instance choicesFintype (τ : Assignment D) : Fintype (Choices D τ) := Fintype.ofFinite _
instance saturatedFintype : Fintype (Saturated D) := Fintype.ofFinite _

def selection (x : Witness D) : Vertex O → Bool :=
  Sum.elim (fun ob=>ob.2==x.1.val ob.1) (fun o=>decide ((x.2 (D.clause o)).val=o))

theorem selection_independent (x : Witness D) : Independent D (selection D x) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro o
    simp only [selection,Sum.elim_inl,beq_iff_eq]
    exact fun h=>Bool.false_ne_true (h.1.trans h.2.symm)
  · intro o
    simp only [selection,Sum.elim_inl,beq_iff_eq]
    have he := x.1.property (D.next o) o (D.variable_next o)
    intro h
    exact Bool.false_ne_true (h.2.trans (he.trans h.1.symm))
  · intro o p hn he
    simp only [selection,Sum.elim_inr,decide_eq_true_eq]
    intro h
    exact hn (h.1.symm.trans ((congrArg (fun c=>(x.2 c).val) he).trans h.2))
  · intro o
    simp only [selection,Sum.elim_inr,Sum.elim_inl,decide_eq_true_eq,beq_iff_eq]
    rintro ⟨ho,hb⟩
    have ht := (x.2 (D.clause o)).property.2
    rw [ho] at ht
    rw [ht] at hb
    cases D.sign o <;> simp_all

def selectedVarsEquiv (x : Witness D) : SelectedVars (selection D x) ≃ Fin O where
  toFun p := p.val.1
  invFun o := ⟨(o,x.1.val o),by simp [selection]⟩
  left_inv p := by
    apply Subtype.ext
    rcases p with ⟨⟨o,b⟩,hp⟩
    simp only [selection,Sum.elim_inl,beq_iff_eq] at hp
    exact Prod.ext rfl hp.symm
  right_inv _ := rfl

def selectedClausesEquiv (x : Witness D) : SelectedClauses (selection D x) ≃ Fin C where
  toFun p := D.clause p.val
  invFun c := ⟨(x.2 c).val,by
    apply decide_eq_true_eq.mpr
    exact congrArg (fun d=>(x.2 d).val) (x.2 c).property.1⟩
  left_inv p := by apply Subtype.ext; exact of_decide_eq_true p.property
  right_inv c := (x.2 c).property.1

theorem selection_size (x : Witness D) : size (selection D x)=O+C := by
  unfold size
  rw [Fintype.card_congr (selectedVarsEquiv D x),Fintype.card_congr (selectedClausesEquiv D x)]
  simp

def toSaturated (x : Witness D) : Saturated D :=
  ⟨selection D x,selection_independent D x,selection_size D x⟩

theorem saturated_variable (s : Saturated D) (o p : Fin O) (h : D.var o=D.var p) :
    s.val (.inl (o,true))=s.val (.inl (p,true)) := by
  have hv := (saturated D s.val s.property.1 (by rw [s.property.2])).1
  apply sameCycle_bool D.next (fun o=>s.val (.inl (o,true))) _ o p (D.same_variable_cycle o p h)
  intro a ha
  obtain ⟨b,hb⟩ := hv (D.next a)
  cases b
  · exact False.elim (s.property.1.2.1 a ⟨ha,hb⟩)
  · exact hb

def assignment (s : Saturated D) : Assignment D :=
  ⟨fun o=>s.val (.inl (o,true)),saturated_variable D s⟩

def chosen (s : Saturated D) (c : Fin C) : Fin O :=
  Classical.choose ((saturated D s.val s.property.1 (by rw [s.property.2])).2 c)

theorem chosen_spec (s : Saturated D) (c : Fin C) :
    D.clause (chosen D s c)=c ∧ s.val (.inr (chosen D s c))=true :=
  Classical.choose_spec ((saturated D s.val s.property.1 (by rw [s.property.2])).2 c)

theorem selected_literal (s : Saturated D) (o : Fin O) (ho : s.val (.inr o)=true) :
    (assignment D s).val o=D.sign o := by
  have hv := (saturated D s.val s.property.1 (by rw [s.property.2])).1
  change s.val (.inl (o,true))=D.sign o
  cases hp : D.sign o
  · apply Bool.eq_false_iff.mpr
    intro h
    exact s.property.1.2.2.2 o ⟨ho,by simpa [hp] using h⟩
  · obtain ⟨b,hb⟩ := hv o
    cases b
    · exact False.elim (s.property.1.2.2.2 o ⟨ho,by simpa [hp] using hb⟩)
    · exact hb

def toWitness (s : Saturated D) : Witness D :=
  ⟨assignment D s,fun c=>⟨chosen D s c,(chosen_spec D s c).1,
    selected_literal D s _ (chosen_spec D s c).2⟩⟩

theorem selection_toWitness (s : Saturated D) : selection D (toWitness D s)=s.val := by
  funext v
  rcases v with ⟨o,b⟩|o
  · change (b==s.val (.inl (o,true)))=s.val (.inl (o,b))
    have hv := (saturated D s.val s.property.1 (by rw [s.property.2])).1 o
    have he := s.property.1.1 o
    cases b <;> cases ht : s.val (.inl (o,true)) <;> cases hf : s.val (.inl (o,false)) <;>
      simp_all
  · apply Bool.eq_iff_iff.mpr
    change decide (chosen D s (D.clause o)=o)=true ↔ s.val (.inr o)=true
    rw [decide_eq_true_eq]
    constructor
    · intro h
      simpa [h] using (chosen_spec D s (D.clause o)).2
    · intro ho
      by_contra hn
      exact s.property.1.2.2.1 _ o hn (chosen_spec D s (D.clause o)).1
        ⟨(chosen_spec D s (D.clause o)).2,ho⟩

theorem selection_injective : Function.Injective (selection D) := by
  rintro ⟨τ,f⟩ ⟨υ,g⟩ h
  have ht : τ=υ := by
    apply Subtype.ext
    funext o
    have hh := congrFun h (.inl (o,true))
    simpa only [selection,Sum.elim_inl,Bool.true_beq] using hh
  subst υ
  congr 1
  funext c
  apply Subtype.ext
  have hh := congrFun h (.inr (f c).val)
  have hf := (f c).property.1
  change decide ((f (D.clause (f c).val)).val=(f c).val)=
    decide ((g (D.clause (f c).val)).val=(f c).val) at hh
  rw [congrArg (fun d=>(f d).val) hf,congrArg (fun d=>(g d).val) hf] at hh
  simp only [decide_true] at hh
  exact (show (g c).val=(f c).val from of_decide_eq_true hh.symm).symm

def saturatedEquiv : Witness D ≃ Saturated D := Equiv.ofBijective (toSaturated D)
  ⟨fun _x _y h=>selection_injective D (congrArg Subtype.val h),
    fun s=>⟨toWitness D s,Subtype.ext (selection_toWitness D s)⟩⟩

theorem cardinality : Fintype.card (Saturated D)=
    ∑τ : Assignment D, ∏c : Fin C,Fintype.card {o : Fin O // D.clause o=c ∧ τ.val o=D.sign o} := by
  rw [←Fintype.card_congr (saturatedEquiv D),Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro τ hτ
  simpa only [Fintype.card_eq_nat_card] using (Fintype.card_pi (α:=fun c : Fin C=>{o : Fin O // D.clause o=c ∧ τ.val o=D.sign o}))

#print axioms saturatedEquiv
#print axioms cardinality
end SourceCountingReduction.CNFIndependentCounting
