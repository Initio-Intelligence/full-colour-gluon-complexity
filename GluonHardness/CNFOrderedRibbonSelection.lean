import GluonHardness.CNFOrderedRibbonComponents

/-! Deleting the redundant half of each two-cycle produces exactly a simple
clique on every clause cycle of size at most three. This is a semantic edge
selection for the existing compiler, not a replacement program. -/
namespace SourceCountingReduction.CNFOrderedRibbon

def keepClause {O : Nat} (θ : Equiv.Perm (Fin O)) (o : Fin O) : Prop :=
  θ o≠o ∧ (θ (θ o)≠o ∨ o<θ o)

def retainedAdjacent {O : Nat} (θ : Equiv.Perm (Fin O)) (o p : Fin O) : Prop :=
  ∃ q,keepClause θ q ∧ ((q=o ∧ θ q=p) ∨ (q=p ∧ θ q=o))

theorem retain_step {O : Nat} (θ : Equiv.Perm (Fin O)) (o : Fin O) (hn : θ o≠o) :
    retainedAdjacent θ o (θ o) := by
  by_cases htwo : θ (θ o)=o
  · rcases lt_or_gt_of_ne hn.symm with hlt|hlt
    · exact ⟨o,⟨hn,Or.inr hlt⟩,Or.inl ⟨rfl,rfl⟩⟩
    · refine ⟨θ o,⟨?_,Or.inr ?_⟩,Or.inr ⟨rfl,htwo⟩⟩
      · simpa only [htwo] using hn.symm
      · simpa only [htwo] using hlt
  · exact ⟨o,⟨hn,Or.inl htwo⟩,Or.inl ⟨rfl,rfl⟩⟩

theorem retainedAdjacent_symm {O : Nat} (θ : Equiv.Perm (Fin O)) {o p : Fin O}
    (h : retainedAdjacent θ o p) : retainedAdjacent θ p o := by
  obtain ⟨q,hq,h⟩ := h
  exact ⟨q,hq,h.elim Or.inr Or.inl⟩

theorem retainedAdjacent_cycle {O : Nat} (θ : Equiv.Perm (Fin O)) {o p : Fin O}
    (h : retainedAdjacent θ o p) : o≠p ∧ θ.SameCycle o p := by
  obtain ⟨q,hq,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact ⟨hq.1.symm,(Equiv.Perm.SameCycle.refl θ q).apply_right⟩
  · exact ⟨hq.1,((Equiv.Perm.SameCycle.refl θ q).apply_right).symm⟩

theorem two_cycle_reaches {O : Nat} (θ : Equiv.Perm (Fin O)) (o : Fin O)
    (h : θ (θ o)=o) (k : Nat) : (θ^k) o=o ∨ (θ^k) o=θ o := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    rcases ih with ih|ih
    · exact Or.inr (congrArg θ ih)
    · exact Or.inl ((congrArg θ ih).trans h)

theorem three_cycle_reaches {O : Nat} (θ : Equiv.Perm (Fin O)) (o : Fin O)
    (h : θ (θ (θ o))=o) (k : Nat) :
    (θ^k) o=o ∨ (θ^k) o=θ o ∨ (θ^k) o=θ (θ o) := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    rcases ih with ih|ih|ih
    · exact Or.inr (Or.inl (congrArg θ ih))
    · exact Or.inr (Or.inr (congrArg θ ih))
    · exact Or.inl ((congrArg θ ih).trans h)

theorem cycle_retainedAdjacent {O : Nat} (θ : Equiv.Perm (Fin O)) {o p : Fin O}
    (hshort : θ o=o ∨ θ (θ o)=o ∨ θ (θ (θ o))=o)
    (hne : o≠p) (hc : θ.SameCycle o p) : retainedAdjacent θ o p := by
  rcases hshort with hfix|htwo|hthree
  · exact False.elim (hne (hc.eq_of_left hfix))
  · obtain ⟨k,hk⟩ := hc.exists_nat_pow_eq
    rcases two_cycle_reaches θ o htwo k with hp|hp
    · exact False.elim (hne (hp.symm.trans hk))
    · have hp' : p=θ o := hk.symm.trans hp
      rw [hp'] at hne ⊢
      exact retain_step θ o hne.symm
  · obtain ⟨k,hk⟩ := hc.exists_nat_pow_eq
    rcases three_cycle_reaches θ o hthree k with hp|hp|hp
    · exact False.elim (hne (hp.symm.trans hk))
    · have hp' : p=θ o := hk.symm.trans hp
      rw [hp'] at hne ⊢
      exact retain_step θ o hne.symm
    · have hp' : p=θ (θ o) := hk.symm.trans hp
      have hback : θ p=o := by rw [hp',hthree]
      have hstep := retain_step θ p (by simpa only [hback] using hne)
      rw [hback] at hstep
      exact retainedAdjacent_symm θ hstep

theorem retainedAdjacent_iff {O : Nat} (θ : Equiv.Perm (Fin O)) (o p : Fin O)
    (hshort : θ o=o ∨ θ (θ o)=o ∨ θ (θ (θ o))=o) :
    retainedAdjacent θ o p ↔ o≠p ∧ θ.SameCycle o p :=
  ⟨retainedAdjacent_cycle θ,fun h => cycle_retainedAdjacent θ hshort h.1 h.2⟩

theorem retained_edge_unique {O : Nat} (θ : Equiv.Perm (Fin O)) {o p : Fin O}
    (ho : keepClause θ o) (hp : keepClause θ p)
    (he : (o=p ∧ θ o=θ p) ∨ (o=θ p ∧ θ o=p)) : o=p := by
  rcases he with h|⟨hback,hnext⟩
  · exact h.1
  · have htwo : θ (θ o)=o := by rw [hnext,←hback]
    have htwo' : θ (θ p)=p := by rw [←hback,hnext]
    have hl : o<θ o := ho.2.resolve_left (not_not.mpr htwo)
    have hr : p<θ p := hp.2.resolve_left (not_not.mpr htwo')
    rw [hnext] at hl
    rw [←hback] at hr
    exact False.elim ((lt_irrefl o) (hl.trans hr))

#print axioms retainedAdjacent_iff
#print axioms retained_edge_unique
end SourceCountingReduction.CNFOrderedRibbon
