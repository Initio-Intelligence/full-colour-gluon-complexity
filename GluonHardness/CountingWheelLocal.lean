import GluonHardness.CoalitionIndependentExtraction
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Fin

/-! The counting wheel enforces distinct port colors in its unselected state.
Four parallel copies of each original base edge, three additional center-first
corner edges, and a negative triangle on the three corners implement this
integer score. This file proves local semantics only; no planar compiler or
global counting reduction is assumed or asserted. -/
namespace CountingWheelLocal
open CoalitionLocalGadget
open scoped BigOperators
set_option maxHeartbeats 600000

def triangle {α : Type*} [DecidableEq α] (c : Fin 7 → α) : Int :=
  eqWeight (c 1) (c 3) + eqWeight (c 3) (c 5) + eqWeight (c 5) (c 1)

def score {α : Type*} [DecidableEq α] (c : Fin 7 → α) : Int :=
  4 * vertexBase c + 3 * eqWeight (c 0) (c 1) - triangle c

def DistinctCorners {α : Type*} (c : Fin 7 → α) : Prop :=
  c 1 ≠ c 3 ∧ c 3 ≠ c 5 ∧ c 5 ≠ c 1

theorem triangle_nonneg {α : Type*} [DecidableEq α] (c : Fin 7 → α) :
    0 ≤ triangle c := by
  unfold triangle eqWeight
  split_ifs <;> omega

theorem triangle_zero_iff {α : Type*} [DecidableEq α] (c : Fin 7 → α) :
    triangle c = 0 ↔ DistinctCorners c := by
  unfold triangle eqWeight DistinctCorners
  split_ifs <;> simp_all

theorem triangle_selected {α : Type*} [DecidableEq α] (c : Fin 7 → α)
    (hb : vertexBase c = 3) (hs : c 0 = c 1) : triangle c = 3 := by
  have h1 := selected_corner c hb hs (0 : Fin 3)
  have h3 := selected_corner c hb hs (1 : Fin 3)
  have h5 := selected_corner c hb hs (2 : Fin 3)
  change c 1 = c 0 at h1
  change c 3 = c 0 at h3
  change c 5 = c 0 at h5
  simp [triangle, h1, h3, h5, eqWeight]

theorem score_bound {α : Type*} [DecidableEq α] (c : Fin 7 → α) :
    score c ≤ 12 := by
  have hb := vertexBase_bound c
  have ht := triangle_nonneg c
  by_cases hmax : vertexBase c = 3
  · by_cases hs : c 0 = c 1
    · simp [score, hmax, triangle_selected c hmax hs, eqWeight, hs]
    · simp only [score, hmax, eqWeight, if_neg hs]
      omega
  · have he : eqWeight (c 0) (c 1) ≤ 1 := by unfold eqWeight; split_ifs <;> omega
    unfold score
    omega

theorem score_max_iff {α : Type*} [DecidableEq α] (c : Fin 7 → α) :
    score c = 12 ↔ vertexBase c = 3 ∧ (c 0 = c 1 ∨ DistinctCorners c) := by
  have hb := vertexBase_bound c
  have ht := triangle_nonneg c
  have he : eqWeight (c 0) (c 1) ≤ 1 := by unfold eqWeight; split_ifs <;> omega
  constructor
  · intro h
    have hm : vertexBase c = 3 := by unfold score at h; omega
    refine ⟨hm, ?_⟩
    by_cases hs : c 0 = c 1
    · exact Or.inl hs
    · right
      apply (triangle_zero_iff c).mp
      simp only [score, hm, eqWeight, if_neg hs] at h
      omega
  · rintro ⟨hm, hs | hd⟩
    · simp [score, hm, triangle_selected c hm hs, eqWeight, hs]
    · have ht0 := (triangle_zero_iff c).mpr hd
      have hs : c 0 ≠ c 1 := by
        intro hs
        have := triangle_selected c hm hs
        omega
      simp [score, hm, ht0, eqWeight, hs]

theorem max_port_eq_iff {α : Type*} [DecidableEq α] (c : Fin 7 → α)
    (hm : score c = 12) (i : Fin 3) :
    c (corner i) = c (corner (nextCorner i)) ↔ c 0 = c 1 := by
  obtain ⟨hb, hs | hd⟩ := (score_max_iff c).mp hm
  · simp [selected_corner c hb hs, hs]
  · have hn : c 0 ≠ c 1 := by
      intro hs
      have h := triangle_selected c hb hs
      have hz := (triangle_zero_iff c).mpr hd
      omega
    rcases hd with ⟨h13, h35, h51⟩
    fin_cases i <;> simp_all [corner, nextCorner]

def SelectedPattern {α : Type*} (c : Fin 7 → α) : Prop :=
  c 1 = c 0 ∧ c 3 = c 0 ∧ c 5 = c 0 ∧
  c 2 ≠ c 0 ∧ c 4 ≠ c 0 ∧ c 6 ≠ c 0

def UnselectedPattern {α : Type*} (c : Fin 7 → α) : Prop :=
  c 2 = c 0 ∧ c 4 = c 0 ∧ c 6 = c 0 ∧
  c 1 ≠ c 0 ∧ c 3 ≠ c 0 ∧ c 5 ≠ c 0 ∧ DistinctCorners c

theorem selected_pattern_iff {α : Type*} [DecidableEq α] (c : Fin 7 → α) :
    score c = 12 ∧ c 0 = c 1 ↔ SelectedPattern c := by
  constructor
  · rintro ⟨hm, hs⟩
    have hb := ((score_max_iff c).mp hm).1
    rcases vertexBase_max_alternates c hb with h | h
    · have h0 := congrFun h (0 : Fin 6)
      have h1 := congrFun h (1 : Fin 6)
      have h2 := congrFun h (2 : Fin 6)
      have h3 := congrFun h (3 : Fin 6)
      have h4 := congrFun h (4 : Fin 6)
      have h5 := congrFun h (5 : Fin 6)
      simp_all [selectedBits, ringLabel, SelectedPattern, ne_comm, eq_comm]
    · have h0 := congrFun h (0 : Fin 6)
      simp [selectedBits, ringLabel, hs] at h0
  · rintro ⟨h1, h3, h5, h2, h4, h6⟩
    constructor
    · norm_num [score, vertexBase, triangle, Fin.sum_univ_succ,
        ringLabel, ringNext, eqWeight, h1, h3, h5, h2, h4, h6,
        Ne.symm h2, Ne.symm h4, Ne.symm h6]
    · exact h1.symm

theorem unselected_pattern_iff {α : Type*} [DecidableEq α] (c : Fin 7 → α) :
    score c = 12 ∧ c 0 ≠ c 1 ↔ UnselectedPattern c := by
  constructor
  · rintro ⟨hm, hs⟩
    obtain ⟨hb, hd⟩ := (score_max_iff c).mp hm
    have hd := hd.resolve_left hs
    rcases vertexBase_max_alternates c hb with h | h
    · have h0 := congrFun h (0 : Fin 6)
      simp [selectedBits, ringLabel, hs] at h0
    · have h0 := congrFun h (0 : Fin 6)
      have h1 := congrFun h (1 : Fin 6)
      have h2 := congrFun h (2 : Fin 6)
      have h3 := congrFun h (3 : Fin 6)
      have h4 := congrFun h (4 : Fin 6)
      have h5 := congrFun h (5 : Fin 6)
      simp_all [selectedBits, ringLabel, UnselectedPattern, ne_comm, eq_comm]
  · rintro ⟨h2, h4, h6, h1, h3, h5, hd⟩
    have ht := (triangle_zero_iff c).mpr hd
    constructor
    · norm_num [score, vertexBase, ht, Fin.sum_univ_succ,
        ringLabel, ringNext, eqWeight, h2, h4, h6, h1, h3, h5,
        Ne.symm h1, Ne.symm h3, Ne.symm h5]
    · exact Ne.symm h1

#print axioms score_bound
#print axioms score_max_iff
#print axioms max_port_eq_iff
#print axioms selected_pattern_iff
#print axioms unselected_pattern_iff
end CountingWheelLocal
