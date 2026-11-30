import GluonHardness.EncodedRibbonReindex
import GluonHardness.PermutationPairTransport

noncomputable section
namespace SourceCountingReduction.EncodedRibbonReindex
open CoalitionRibbonSplice

theorem restrict_transport {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (E : A ≃ B) (σ : Equiv.Perm A) (τ : Equiv.Perm B)
    (hσ : ∀a,E (σ a)=τ (E a)) (S : Finset A) (T : Finset B)
    (hmem : ∀a,a∈S ↔ E a∈T) (x : S) :
    E (PermutationFirstReturn.restrict σ S x).val=
      (PermutationFirstReturn.restrict τ T ⟨E x.val,(hmem x.val).mp x.property⟩).val := by
  let y : T := ⟨E (PermutationFirstReturn.restrict σ S x).val,
    (hmem _).mp (PermutationFirstReturn.restrict σ S x).property⟩
  have he : PermutationFirstReturn.restrict τ T ⟨E x.val,(hmem x.val).mp x.property⟩=y := by
    apply PermutationFirstReturn.restrict_eq_of_path τ T _ y (PermutationFirstReturn.time σ S x)
      (PermutationFirstReturn.time_pos σ S x)
    · change (τ^PermutationFirstReturn.time σ S x) (E x.val)=E _
      rw [←commute_power E σ τ hσ]
      rfl
    · intro k hk hkn hm
      have hh : E ((σ^k) x.val)∈T := by rw [commute_power E σ τ hσ]; exact hm
      exact PermutationFirstReturn.before_time σ S x hk hkn ((hmem _).mpr hh)
  exact (congrArg Subtype.val he).symm

#print axioms restrict_transport
end SourceCountingReduction.EncodedRibbonReindex
