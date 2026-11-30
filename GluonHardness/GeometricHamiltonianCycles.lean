import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! Sets of unordered edges of full cyclic permutations enumerate labeled
undirected Hamiltonian cycles without orientation or choice of starting point. -/
noncomputable section
namespace GeometricHamiltonian
open Equiv Finset
abbrev Pair (m : ℕ) := Fin m × Fin m

def ordered {m : ℕ} (i j : Fin m) : Pair m := (min i j, max i j)

def pairs (m : ℕ) : Finset (Pair m) := univ.filter fun e => e.1 < e.2

theorem pair_count (m : ℕ) : (pairs m).card = m.choose 2 := by
  simpa [pairs] using (Fintype.card_product_filter_lt (α := Fin m))

def edges {m : ℕ} (p : Perm (Fin m)) := univ.image fun i => ordered i (p i)

def cycles (m : ℕ) : Finset (Finset (Pair m)) := by
  classical
  exact (univ.filter fun p : Perm (Fin m) => p.IsCycleOn (univ : Finset (Fin m))).image edges

theorem mem_cycles {m : ℕ} {C : Finset (Pair m)} :
    C ∈ cycles m ↔ ∃ p : Perm (Fin m), p.IsCycleOn (univ : Finset (Fin m)) ∧ edges p = C := by
  classical
  simp [cycles]

theorem cycle_count (m : ℕ) : (cycles m).card ≤ m.factorial := by
  classical
  unfold cycles
  exact card_image_le.trans ((card_filter_le ..).trans_eq (by simp [Fintype.card_perm]))

private theorem no_short_return {m k : ℕ} {p : Perm (Fin m)}
    (h : p.IsCycleOn (univ : Finset (Fin m))) (i : Fin m) (hk : 0<k) (hlt : k<m) :
    (p^k) i ≠ i := by
  intro he
  have hd := (h.pow_apply_eq (mem_univ i)).mp he
  simp only [card_univ,Fintype.card_fin] at hd
  exact (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hk hd)

private theorem ordered_cases {m : ℕ} {i j k l : Fin m} (h : ordered i j=ordered k l) :
    (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  by_cases h₁ : i≤j <;> by_cases h₂ : k≤l <;>
    simp [ordered,min_def,max_def,h₁,h₂,le_of_not_ge, *] at h ⊢ <;> omega

theorem cycle_edges {m : ℕ} (hm : 3≤m) {C : Finset (Pair m)} (hc : C∈cycles m) :
    C.card=m ∧ C⊆pairs m := by
  obtain ⟨p,hp,rfl⟩ := mem_cycles.mp hc
  constructor
  · have inj : Function.Injective (fun i => ordered i (p i)) := by
      intro i j hij
      rcases ordered_cases hij with e|⟨h₁,h₂⟩
      · exact e.1
      · exact False.elim (no_short_return hp i (k:=2) (by decide) (by omega)
          (by simpa [pow_two,Perm.mul_apply,h₂] using h₁.symm))
    rw [edges,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    have hn : p i≠i := by simpa using no_short_return hp i (k:=1) (by decide) (by omega)
    rcases lt_or_gt_of_ne hn with h|h <;> simp [ordered,pairs,le_of_lt h,h]

theorem cycles_nonempty {m : ℕ} (hm : 3≤m) : (cycles m).Nonempty := by
  let p := finRotate m
  have hs : p.support=univ := support_finRotate_of_le (by omega)
  have hf : ∀ i, p i ≠ i := fun i => Perm.mem_support.mp (hs ▸ mem_univ i)
  refine ⟨edges p,mem_cycles.mpr ⟨p,?_,rfl⟩⟩
  change (finRotate m).IsCycleOn (univ : Finset (Fin m))
  convert (isCycle_finRotate_of_le (n:=m) (by omega)).isCycleOn using 1
  ext i; simp [←show p = finRotate m from rfl,hf]

def cycleSum {m : ℕ} (weight : Pair m → ℚ) : ℚ :=
  ∑ C ∈ cycles m, ∏ e ∈ C, weight e

def squared {m : ℕ} (P : Fin m → ℚ×ℚ) (e : Pair m) : ℚ :=
  ((P e.1).1-(P e.2).1)^2+((P e.1).2-(P e.2).2)^2

def kernel {m : ℕ} (P : Fin m → ℚ×ℚ) := cycleSum fun e => (squared P e)⁻¹

theorem squared_pos {m : ℕ} {P : Fin m → ℚ×ℚ} (hP : Function.Injective P)
    {e : Pair m} (he : e∈pairs m) : 0<squared P e := by
  obtain ⟨i,j⟩ := e
  have hij : i<j := (mem_filter.mp he).2
  have hn := hP.ne hij.ne
  by_contra! h
  unfold squared at h
  have h₁ : (P i).1=(P j).1 := by nlinarith [sq_nonneg ((P i).2-(P j).2)]
  have h₂ : (P i).2=(P j).2 := by nlinarith [sq_nonneg ((P i).1-(P j).1)]
  exact hn (Prod.ext h₁ h₂)

theorem kernel_positive {m : ℕ} (hm : 3≤m) {P : Fin m → ℚ×ℚ}
    (hP : Function.Injective P) : 0<kernel P := by
  unfold kernel cycleSum
  apply sum_pos
  · intro C hC
    exact prod_pos fun e he => inv_pos.mpr (squared_pos hP ((cycle_edges hm hC).2 he))
  · exact cycles_nonempty hm

end GeometricHamiltonian
