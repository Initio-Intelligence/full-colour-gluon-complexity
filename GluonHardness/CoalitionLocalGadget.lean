import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-! Finite local check for the two six-vertex classical coalition gadgets in
Bachrach et al., arXiv:1108.5248v2, Fig.3. This is not a source-hardness proof. -/
namespace CoalitionLocalGadget
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def same {α : Type*} [DecidableEq α] (c : Fin 6 → α) (i j : Fin 6) : ℤ :=
  if c i=c j then 1 else 0

/-- Vertex order a,b,x,x',a',b'. Scale C is factored out. -/
def alpha {α : Type*} [DecidableEq α] (c : Fin 6 → α) : ℤ :=
  2*(same c 0 1+same c 1 2+same c 2 3+same c 3 0+same c 3 4+same c 4 5)-
  2*(same c 0 2+same c 1 3+same c 3 5)-8*(same c 0 4+same c 1 5)

def beta {α : Type*} [DecidableEq α] (c : Fin 6 → α) : ℤ :=
  alpha c-same c 0 1-same c 4 5

def Certificate (c : Fin 6 → Fin 6) : Prop :=
    alpha c ≤ 6 ∧ beta c ≤ 5 ∧
    (alpha c=6 → c 0≠c 4 ∧ c 1≠c 5 ∧ (c 0=c 1 ∨ c 4=c 5)) ∧
    (beta c=5 → c 0≠c 4 ∧ c 1≠c 5 ∧ (c 0=c 1 ↔ c 4≠c 5))

instance (c : Fin 6 → Fin 6) : Decidable (Certificate c) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem certificate_values (a b : Fin 6) : ∀ c d e f : Fin 6,
    Certificate ![a,b,c,d,e,f] := by
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem finite_certificate (c : Fin 6 → Fin 6) : Certificate c := by
  have hc : c = ![c 0,c 1,c 2,c 3,c 4,c 5] := by
    funext i
    fin_cases i <;> rfl
  rw [hc]
  exact certificate_values _ _ _ _ _ _

#print axioms finite_certificate
end CoalitionLocalGadget
