import GluonHardness.SubdivisionExactQuotients

/-! Actual first-return permutation on a selected subset of a finite permutation. -/
noncomputable section
namespace PermutationFirstReturn
open Equiv
variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
theorem exists_return (σ : Perm α) (S : Finset α) (x : S) :
    ∃ n : Nat,0<n ∧ (σ^n) x.val∈S := by
  refine ⟨orderOf σ,orderOf_pos σ,?_⟩
  simpa only [pow_orderOf_eq_one,Perm.one_apply] using x.property

def time (σ : Perm α) (S : Finset α) (x : S) : Nat := Nat.find (exists_return σ S x)

theorem time_pos (σ : Perm α) (S : Finset α) (x : S) : 0<time σ S x :=
  (Nat.find_spec (exists_return σ S x)).1
theorem time_mem (σ : Perm α) (S : Finset α) (x : S) : (σ^(time σ S x)) x.val∈S :=
  (Nat.find_spec (exists_return σ S x)).2
theorem time_le (σ : Perm α) (S : Finset α) (x : S) {n : Nat} (hn : 0<n)
    (hm : (σ^n) x.val∈S) : time σ S x≤n := Nat.find_min' _ ⟨hn,hm⟩
theorem before_time (σ : Perm α) (S : Finset α) (x : S) {n : Nat}
    (hn : 0<n) (hlt : n<time σ S x) : (σ^n) x.val∉S := by
  intro hm
  exact (Nat.not_le_of_gt hlt) (time_le σ S x hn hm)

def next (σ : Perm α) (S : Finset α) (x : S) : S := ⟨(σ^(time σ S x)) x.val,time_mem σ S x⟩

theorem next_injective_ordered (σ : Perm α) (S : Finset α) (x y : S)
    (he : next σ S x=next σ S y) (ht : time σ S x≤time σ S y) : x=y := by
  have hev : (σ^(time σ S x)) x.val=(σ^(time σ S y)) y.val := congrArg Subtype.val he
  have hp : x.val=(σ^(time σ S y-time σ S x)) y.val := by
    apply (σ^(time σ S x)).injective
    rw [← Perm.mul_apply,← pow_add,Nat.add_sub_of_le ht]
    exact hev
  by_cases hz : time σ S y-time σ S x=0
  · apply Subtype.ext
    simpa only [hz,pow_zero,Perm.one_apply] using hp
  · have hn := time_pos σ S x
    exact False.elim ((before_time σ S y (Nat.pos_of_ne_zero hz) (by omega)) (hp ▸ x.property))

theorem next_injective (σ : Perm α) (S : Finset α) : Function.Injective (next σ S) := by
  intro x y he
  rcases le_total (time σ S x) (time σ S y) with h | h
  · exact next_injective_ordered σ S x y he h
  · exact (next_injective_ordered σ S y x he.symm h).symm

def restrict (σ : Perm α) (S : Finset α) : Perm S :=
  Equiv.ofBijective (next σ S) ⟨next_injective σ S,Finite.surjective_of_injective (next_injective σ S)⟩

@[simp] theorem restrict_val (σ : Perm α) (S : Finset α) (x : S) :
    (restrict σ S x).val=(σ^(time σ S x)) x.val := rfl

theorem step_sameCycle (σ : Perm α) (S : Finset α) (x : S) :
    σ.SameCycle x.val (restrict σ S x).val := (Perm.SameCycle.refl _ _).pow_right

theorem sameCycle_of_pow (σ : Perm α) (S : Finset α) (n : Nat) (x y : S)
    (he : (σ^n) x.val=y.val) : (restrict σ S).SameCycle x y := by
  induction n using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    by_cases hn : n=0
    · have hxy : x=y := Subtype.ext (by simpa [hn] using he)
      subst y
      exact Perm.SameCycle.refl _ _
    · have ht : time σ S x≤n := time_le σ S x (Nat.pos_of_ne_zero hn) (he ▸ y.property)
      have hr := time_pos σ S x
      have hp : (σ^(n-time σ S x)) (restrict σ S x).val=y.val := by
        rw [restrict_val,← Perm.mul_apply,← pow_add,Nat.sub_add_cancel ht]
        exact he
      exact ((Perm.SameCycle.refl (restrict σ S) x).apply_right).trans
        (ih (n-time σ S x) (by omega) _ _ hp)

theorem sameCycle_iff (σ : Perm α) (S : Finset α) (x y : S) :
    (restrict σ S).SameCycle x y ↔ σ.SameCycle x.val y.val := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
    have hp : ∀ n,σ.SameCycle x.val (((restrict σ S)^n) x).val := by
      intro n
      induction n with
      | zero => exact Perm.SameCycle.refl _ _
      | succ n ih =>
        rw [pow_succ',Perm.mul_apply]
        exact ih.trans (step_sameCycle σ S _)
    simpa only [hn] using hp n
  · intro h
    obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
    exact sameCycle_of_pow σ S n x y hn

theorem restrict_eq_of_path (σ : Perm α) (S : Finset α) (x y : S) (n : Nat)
    (hn : 0<n) (he : (σ^n) x.val=y.val)
    (hskip : ∀ k,0<k → k<n → (σ^k) x.val∉S) : restrict σ S x=y := by
  have ht := time_le σ S x hn (he ▸ y.property)
  have htime : time σ S x=n := by
    by_contra hh
    exact hskip _ (time_pos σ S x) (by omega) (time_mem σ S x)
  apply Subtype.ext
  rw [restrict_val,htime,he]

omit [Fintype α] [DecidableEq α] in
theorem backward_power (σ : Perm α) (n k : Nat) (hk : k≤n) (x : α) :
    (σ.symm^k) ((σ^n) x)=(σ^(n-k)) x := by
  calc
    (σ.symm^k) ((σ^n) x)=(σ.symm^k) ((σ^k) ((σ^(n-k)) x)) := by
      congr 1
      rw [← Perm.mul_apply,← pow_add,Nat.add_sub_of_le hk]
    _ = (σ^(n-k)) x := by
      change (σ⁻¹^k) ((σ^k) ((σ^(n-k)) x))=_
      rw [inv_pow]
      exact (σ^k).symm_apply_apply _

theorem restrict_inverse_apply (σ : Perm α) (S : Finset α) (x : S) :
    restrict σ.symm S (restrict σ S x)=x := by
  apply restrict_eq_of_path σ.symm S (restrict σ S x) x (time σ S x) (time_pos σ S x)
  · rw [restrict_val,backward_power σ _ _ (le_refl _)]
    simp
  · intro k hk hkn hm
    rw [restrict_val,backward_power σ _ _ (Nat.le_of_lt hkn)] at hm
    exact before_time σ S x (by omega) (by omega) hm

theorem restrict_symm (σ : Perm α) (S : Finset α) :
    restrict σ.symm S=(restrict σ S).symm := by
  apply Equiv.ext
  intro y
  obtain ⟨x,rfl⟩ := (restrict σ S).surjective y
  rw [restrict_inverse_apply,Equiv.symm_apply_apply]

#print axioms restrict
#print axioms sameCycle_iff
#print axioms restrict_symm
end PermutationFirstReturn
