import GluonHardness.CoalitionGadgetGeneral
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

/-! Exact maximum fibers of the six-vertex alpha and beta pieces. Unlike the
decision certificate, this records every possible internal-color assignment. -/
namespace CountingCoalitionLocal
open CoalitionLocalGadget
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def AlphaShape {α : Type*} [DecidableEq α] (c : Fin 6 → α) : Prop :=
  c 0 ≠ c 4 ∧ c 1 ≠ c 5 ∧
    (if c 0 = c 1 then
      if c 4 = c 5 then c 2 = c 3 else c 2 = c 4 ∧ c 3 = c 4
    else c 4 = c 5 ∧ c 2 = c 1 ∧ c 3 = c 0)

instance {α : Type*} [DecidableEq α] (c : Fin 6 → α) : Decidable (AlphaShape c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem finite_shapes_values (a b : Fin 6) : ∀x y c d : Fin 6,
    alpha ![a,b,x,y,c,d] = 6 ↔ AlphaShape ![a,b,x,y,c,d] := by
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem finite_shapes (c : Fin 6 → Fin 6) : alpha c = 6 ↔ AlphaShape c := by
  have he : c = ![c 0,c 1,c 2,c 3,c 4,c 5] := by funext i; fin_cases i <;> rfl
  rw [he]
  exact finite_shapes_values _ _ _ _ _ _

theorem alpha_max_iff {α : Type*} [DecidableEq α] (c : Fin 6 → α) :
    alpha c = 6 ↔ AlphaShape c := by
  obtain ⟨d,hd⟩ := relabel c
  simpa only [AlphaShape,alpha,same,ne_eq,hd] using finite_shapes d

theorem beta_max_iff {α : Type*} [DecidableEq α] (c : Fin 6 → α) :
    beta c = 5 ↔ AlphaShape c ∧ (c 0 = c 1 ↔ c 4 ≠ c 5) := by
  constructor
  · intro hb
    have hflip := ((certificate c).2.2.2 hb).2.2
    refine ⟨(alpha_max_iff c).mp ?_,hflip⟩
    unfold beta same at hb
    by_cases h1 : c 0 = c 1 <;> by_cases h2 : c 4 = c 5 <;> simp_all <;> omega
  · rintro ⟨hs,hflip⟩
    have ha := (alpha_max_iff c).mpr hs
    unfold beta
    rw [ha]
    by_cases h1 : c 0 = c 1 <;> by_cases h2 : c 4 = c 5 <;> simp_all [same]

noncomputable def alphaCount (q : Nat) (a b c d : Fin q) : Nat :=
  Fintype.card {xy : Fin q × Fin q // alpha ![a,b,xy.1,xy.2,c,d] = 6}

noncomputable def betaCount (q : Nat) (a b c d : Fin q) : Nat :=
  Fintype.card {xy : Fin q × Fin q // beta ![a,b,xy.1,xy.2,c,d] = 5}

theorem alphaCount_eq (q : Nat) (a b c d : Fin q) :
    alphaCount q a b c d =
      if a≠c ∧ b≠d then (if a=b then (if c=d then q else 1) else if c=d then 1 else 0) else 0 := by
  classical
  unfold alphaCount
  rw [Fintype.card_subtype]
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_prod_type,alpha_max_iff,AlphaShape]
  by_cases hac : a=c <;> by_cases hbd : b=d <;>
    by_cases hab : a=b <;> by_cases hcd : c=d <;>
    simp [hac,hbd,hab,hcd,Finset.sum_ite_irrel,ite_and]

theorem betaCount_eq (q : Nat) (a b c d : Fin q) :
    betaCount q a b c d =
      if a≠c ∧ b≠d ∧ ((a=b ∧ c≠d) ∨ (a≠b ∧ c=d)) then 1 else 0 := by
  classical
  unfold betaCount
  rw [Fintype.card_subtype]
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_prod_type,beta_max_iff,AlphaShape]
  by_cases hac : a=c <;> by_cases hbd : b=d <;>
    by_cases hab : a=b <;> by_cases hcd : c=d <;>
    simp [hac,hbd,hab,hcd,Finset.sum_ite_irrel,ite_and]

#print axioms alpha_max_iff
#print axioms beta_max_iff
#print axioms alphaCount_eq
#print axioms betaCount_eq
end CountingCoalitionLocal
