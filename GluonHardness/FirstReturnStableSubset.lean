import GluonHardness.PermutationFirstReturn

/-! A further subset needs no extra return steps when the first restricted
successor already belongs to it. This connects source endpoints directly to
full-grid first returns after the route interiors have been suppressed. -/
noncomputable section
namespace PermutationFirstReturn
open Equiv
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem restrict_subset_step (σ : Perm α) (S T : Finset α) (hTS : T ⊆ S)
    (x y : T)
    (he : restrict σ S ⟨x.val,hTS x.property⟩=⟨y.val,hTS y.property⟩) :
    restrict σ T x=y := by
  let xs : S := ⟨x.val,hTS x.property⟩
  apply restrict_eq_of_path σ T x y (time σ S xs) (time_pos σ S xs)
  · exact (restrict_val σ S xs).symm.trans (congrArg Subtype.val he)
  · intro k hk hkt hm
    exact before_time σ S xs hk hkt (hTS hm)

#print axioms restrict_subset_step
end PermutationFirstReturn
