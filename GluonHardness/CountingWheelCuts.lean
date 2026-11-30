import GluonHardness.CountingWheelGraph
import GluonHardness.CoalitionRibbonSplice
import GluonHardness.PermutationFirstReturn

/-! The corrected counting wheel exposes the same three ordered cut roles as
the original cubic-incidence wheel. -/
noncomputable section
namespace CountingWheelCuts
open Color.MedialNetwork Color.RibbonEuler CoalitionRibbonSplice PermutationFirstReturn

def cut (p : Fin 3) : Dart 55 := finProdFinEquiv.symm (![107,103,105] p)
def face : Equiv.Perm (Dart 55) := boundaryPermutation CountingWheelGraph.rotation (selected Finset.univ)

theorem cut_injective : Function.Injective cut := by decide +kernel

theorem cut_label : ∀p,CountingWheelGraph.vertexLabel (cut p)=CoalitionLocalGadget.corner p := by decide +kernel

theorem face_cut : ∀p,face (cut p)=cut (portNext.symm p) := by decide +kernel

def cuts : Finset (Dart 55) := Finset.univ.image cut

def enumeration : Fin 3 ≃ cuts :=
  Equiv.ofBijective (fun i=>⟨cut i,by simp [cuts]⟩) ⟨by
    intro i j he
    exact cut_injective (congrArg Subtype.val he),by
    rintro ⟨d,hd⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
    exact ⟨i,rfl⟩⟩

@[simp] theorem enumeration_val (i : Fin 3) : (enumeration i).val=cut i := rfl

theorem restrict_cut (p : Fin 3) : restrict face cuts (enumeration p)=enumeration (portNext.symm p) := by
  apply restrict_eq_of_path _ _ _ _ 1 (by omega)
  · simpa only [pow_one,enumeration_val] using face_cut p
  · intro k hk hkn; omega

#print axioms restrict_cut
end CountingWheelCuts
