import Mathlib.Data.Set.Finite.Range
import GluonHardness.CoalitionLocalGadget

namespace CoalitionLocalGadget

theorem relabel {α : Type*} [DecidableEq α] (c : Fin 6 → α) :
    ∃ d : Fin 6 → Fin 6, ∀ i j, d i=d j ↔ c i=c j := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Set.range c) ≤ Fintype.card (Fin 6) from Fintype.card_range_le c)
  refine ⟨fun i => e ⟨c i, ⟨i,rfl⟩⟩, ?_⟩
  intro i j
  rw [EmbeddingLike.apply_eq_iff_eq]
  exact Subtype.ext_iff

theorem certificate {α : Type*} [DecidableEq α] (c : Fin 6 → α) :
    alpha c ≤ 6 ∧ beta c ≤ 5 ∧
    (alpha c=6 → c 0≠c 4 ∧ c 1≠c 5 ∧ (c 0=c 1 ∨ c 4=c 5)) ∧
    (beta c=5 → c 0≠c 4 ∧ c 1≠c 5 ∧ (c 0=c 1 ↔ c 4≠c 5)) := by
  obtain ⟨d,hd⟩ := relabel c
  have h := finite_certificate d
  simpa only [Certificate,alpha,beta,same,ne_eq,hd] using h

theorem alpha_extension {α : Type*} [DecidableEq α] (a b a' b' : α)
    (ha : a≠a') (hb : b≠b') (h : a=b ∨ a'=b') :
    ∃ x x' : α, alpha ![a,b,x,x',a',b']=6 := by
  by_cases hab : a=b
  · by_cases hab' : a'=b'
    · refine ⟨a,a,?_⟩
      simp_all [alpha,same,Matrix.cons_val_two,Matrix.cons_val_three]
    · refine ⟨a',a',?_⟩
      simp_all [alpha,same,Matrix.cons_val_two,Matrix.cons_val_three,eq_comm]
  · refine ⟨b,a,?_⟩
    simp_all [alpha,same,Matrix.cons_val_two,Matrix.cons_val_three,eq_comm]

theorem beta_extension {α : Type*} [DecidableEq α] (a b a' b' : α)
    (ha : a≠a') (hb : b≠b') (h : a=b ↔ a'≠b') :
    ∃ x x' : α, beta ![a,b,x,x',a',b']=5 := by
  have ho : a=b ∨ a'=b' := by tauto
  obtain ⟨x,x',hx⟩ := alpha_extension a b a' b' ha hb ho
  refine ⟨x,x',?_⟩
  unfold beta
  rw [hx]
  by_cases hab : a=b <;>
    simp_all [same]

#print axioms certificate
#print axioms alpha_extension
#print axioms beta_extension
end CoalitionLocalGadget
