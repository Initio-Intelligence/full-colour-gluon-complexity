import GluonHardness.PermutationFirstReturn

noncomputable section
namespace PermutationFirstReturn
open Equiv
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- If an edge permutation fixes omitted darts, traversing the original
partially paired boundary skips exactly the omitted vertex darts. -/
theorem boundary_path (σ τ : Perm α) (S : Finset α) (τS : Perm S)
    (hτ : ∀ x : S,(τS x).val=τ x.val) (hfix : ∀ x,x∉S → τ x=x)
    (x : S) (k : Nat) (hk : 0<k) (hkn : k≤time σ.symm S (τS x)) :
    ((τ.trans σ.symm)^k) x.val=(σ.symm^k) (τS x).val := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hz : k=0
    · subst k
      simp only [Nat.zero_add,pow_one,Equiv.trans_apply,hτ]
    · have hkpos : 0<k := Nat.pos_of_ne_zero hz
      rw [pow_succ',Perm.mul_apply,ih hkpos (by omega)]
      change σ.symm (τ ((σ.symm^k) (τS x).val))=_
      rw [hfix _ (before_time σ.symm S (τS x) hkpos (by omega)),pow_succ',Perm.mul_apply]

theorem restrict_boundary (σ τ : Perm α) (S : Finset α) (τS : Perm S)
    (hτ : ∀ x : S,(τS x).val=τ x.val) (hfix : ∀ x,x∉S → τ x=x) :
    restrict (τ.trans σ.symm) S=τS.trans (restrict σ S).symm := by
  apply Equiv.ext
  intro x
  rw [Equiv.trans_apply,← restrict_symm]
  apply restrict_eq_of_path (τ.trans σ.symm) S x (restrict σ.symm S (τS x))
    (time σ.symm S (τS x)) (time_pos σ.symm S (τS x))
  · rw [boundary_path σ τ S τS hτ hfix x _ (time_pos _ _ _) (le_refl _),restrict_val]
  · intro k hk hkn
    rw [boundary_path σ τ S τS hτ hfix x k hk (Nat.le_of_lt hkn)]
    exact before_time σ.symm S (τS x) hk hkn

#print axioms restrict_boundary
end PermutationFirstReturn
