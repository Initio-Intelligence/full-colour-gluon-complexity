import GluonHardness.PermutationFirstReturn

/-! First-return paths commute with an embedding that preserves selected-point
membership. The target may contain other disjoint permutation components. -/
namespace CountingFirstReturnEmbedding
open Equiv.Perm PermutationFirstReturn
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem power_map (f : Equiv.Perm A) (g : Equiv.Perm B) (u : A → B)
    (hu : ∀x,u (f x)=g (u x)) (k : Nat) (x : A) : u ((f^k) x)=(g^k) (u x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,hu,ih,pow_succ',Equiv.Perm.mul_apply]

def selectedMap (S : Finset A) (T : Finset B) (u : A → B)
    (hm : ∀x,u x∈T ↔ x∈S) (x : S) : T := ⟨u x.val,(hm x.val).mpr x.property⟩

theorem restrict_map (f : Equiv.Perm A) (g : Equiv.Perm B) (u : A → B)
    (hu : ∀x,u (f x)=g (u x)) (S : Finset A) (T : Finset B)
    (hm : ∀x,u x∈T ↔ x∈S) (x : S) :
    restrict g T (selectedMap S T u hm x)=selectedMap S T u hm (restrict f S x) := by
  apply restrict_eq_of_path _ _ _ _ (time f S x) (time_pos f S x)
  · change (g^time f S x) (u x.val)=u ((f^time f S x) x.val)
    exact (power_map f g u hu _ _).symm
  · intro k hk hkn
    change (g^k) (u x.val)∉T
    rw [←power_map f g u hu,hm]
    exact before_time f S x hk hkn

#print axioms restrict_map
end CountingFirstReturnEmbedding
