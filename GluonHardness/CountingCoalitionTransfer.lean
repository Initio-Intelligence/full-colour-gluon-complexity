import GluonHardness.CountingCoalitionLocal
import GluonHardness.CountingColorMixerTransfer

/-! Exact two-state row sums of the alpha/beta color transfer operators. -/
namespace CountingCoalitionTransfer
open CountingCoalitionLocal
open scoped BigOperators
set_option maxHeartbeats 800000
abbrev Pair (q : Nat) := Fin q × Fin q
abbrev Vector (q : Nat) := Pair q → Rat

def byType {q : Nat} (s d : Rat) (p : Pair q) : Rat := if p.1=p.2 then s else d
noncomputable def alphaApply {q : Nat} (f : Vector q) (p : Pair q) : Rat :=
  ∑r : Pair q, (alphaCount q p.1 p.2 r.1 r.2 : Rat)*f r
noncomputable def betaApply {q : Nat} (f : Vector q) (p : Pair q) : Rat :=
  ∑r : Pair q, (betaCount q p.1 p.2 r.1 r.2 : Rat)*f r

theorem sum_ne_const {q : Nat} (a : Fin q) (z : Rat) :
    (∑x : Fin q, if x≠a then z else 0) = ((q : Rat)-1)*z := by
  rw [CountingColorMixerTransfer.sum_ne]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem sum_ne_two {q : Nat} (a b : Fin q) (hab : a≠b) (z : Rat) :
    (∑x : Fin q, if x≠a ∧ x≠b then z else 0) = ((q : Rat)-2)*z := by
  simp only [ite_and]
  rw [CountingColorMixerTransfer.sum_ne, sum_ne_const]
  simp only [ne_eq,hab,not_false_eq_true,ite_true]
  ring

theorem alpha_summand_same {q : Nat} (a c d : Fin q) (s t : Rat) :
    (alphaCount q a a c d : Rat)*byType s t (c,d) =
      (if c≠a ∧ d=c then (q : Rat)*s else 0) +
      (if c≠a ∧ d≠a ∧ d≠c then t else 0) := by
  rw [alphaCount_eq]
  by_cases hac : a=c <;> by_cases had : a=d <;> by_cases hcd : c=d <;>
    simp_all [byType,eq_comm]

theorem alpha_summand_distinct {q : Nat} (a b c d : Fin q) (hab : a≠b) (s t : Rat) :
    (alphaCount q a b c d : Rat)*byType s t (c,d) =
      if c≠a ∧ c≠b ∧ d=c then s else 0 := by
  rw [alphaCount_eq]
  by_cases hac : a=c <;> by_cases hbd : b=d <;> by_cases hcd : c=d <;>
    simp_all [byType,eq_comm]

theorem beta_summand_same {q : Nat} (a c d : Fin q) (s t : Rat) :
    (betaCount q a a c d : Rat)*byType s t (c,d) =
      if c≠a ∧ d≠a ∧ d≠c then t else 0 := by
  rw [betaCount_eq]
  by_cases hac : a=c <;> by_cases had : a=d <;> by_cases hcd : c=d <;>
    simp_all [byType,eq_comm]

theorem beta_summand_distinct {q : Nat} (a b c d : Fin q) (hab : a≠b) (s t : Rat) :
    (betaCount q a b c d : Rat)*byType s t (c,d) =
      if c≠a ∧ c≠b ∧ d=c then s else 0 := by
  rw [betaCount_eq]
  by_cases hac : a=c <;> by_cases hbd : b=d <;> by_cases hcd : c=d <;>
    simp_all [byType,eq_comm]

theorem alpha_same {q : Nat} (a : Fin q) (s t : Rat) :
    alphaApply (byType s t) (a,a) =
      (q : Rat)*((q : Rat)-1)*s + ((q : Rat)-1)*((q : Rat)-2)*t := by
  have hcol (c : Fin q) :
      (∑d : Fin q, (alphaCount q a a c d : Rat)*byType s t (c,d)) =
        if c≠a then (q : Rat)*s+((q : Rat)-2)*t else 0 := by
    simp_rw [alpha_summand_same]
    by_cases hc : c=a
    · simp [hc]
    · simp only [ite_and,ne_eq,hc,not_false_eq_true,ite_true,Finset.sum_add_distrib,
        Finset.sum_ite_eq',Finset.mem_univ]
      rw [show (∑d : Fin q, if d≠a then (if d≠c then t else 0) else 0)=
        ((q : Rat)-2)*t from by simpa only [ite_and] using sum_ne_two a c (Ne.symm hc) t]
  simp only [alphaApply,Fintype.sum_prod_type,hcol]
  rw [sum_ne_const]
  ring

theorem alpha_distinct {q : Nat} (a b : Fin q) (hab : a≠b) (s t : Rat) :
    alphaApply (byType s t) (a,b) = ((q : Rat)-2)*s := by
  simp only [alphaApply,Fintype.sum_prod_type]
  simp_rw [alpha_summand_distinct a b _ _ hab]
  simp only [ite_and,Finset.sum_ite_irrel,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const_zero]
  simpa only [ite_and] using sum_ne_two a b hab s

theorem beta_same {q : Nat} (a : Fin q) (s t : Rat) :
    betaApply (byType s t) (a,a) = ((q : Rat)-1)*((q : Rat)-2)*t := by
  have he : betaApply (byType s t) (a,a) = alphaApply (byType 0 t) (a,a) := by
    simp only [alphaApply,betaApply,Fintype.sum_prod_type]
    simp_rw [alpha_summand_same,beta_summand_same]
    simp
  rw [he,alpha_same]
  ring

theorem beta_distinct {q : Nat} (a b : Fin q) (hab : a≠b) (s t : Rat) :
    betaApply (byType s t) (a,b) = ((q : Rat)-2)*s := by
  simp only [betaApply,Fintype.sum_prod_type]
  simp_rw [beta_summand_distinct a b _ _ hab]
  simp only [ite_and,Finset.sum_ite_irrel,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const_zero]
  simpa only [ite_and] using sum_ne_two a b hab s

theorem alpha_byType {q : Nat} (s t : Rat) :
    alphaApply (q := q) (byType s t) = byType
      ((q : Rat)*((q : Rat)-1)*s+((q : Rat)-1)*((q : Rat)-2)*t) (((q : Rat)-2)*s) := by
  funext p
  rcases p with ⟨a,b⟩
  by_cases h : a=b
  · subst b
    simpa [byType] using alpha_same a s t
  · simpa [byType,h] using alpha_distinct a b h s t

theorem beta_byType {q : Nat} (s t : Rat) :
    betaApply (q := q) (byType s t) = byType
      (((q : Rat)-1)*((q : Rat)-2)*t) (((q : Rat)-2)*s) := by
  funext p
  rcases p with ⟨a,b⟩
  by_cases h : a=b
  · subst b
    simpa [byType] using beta_same a s t
  · simpa [byType,h] using beta_distinct a b h s t

#print axioms alpha_byType
#print axioms beta_byType
end CountingCoalitionTransfer
