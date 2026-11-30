import GluonHardness.EncodedCountingColorMixerStripCoordinates

/-! The emitted class list retains every literal edge, with its exact weight class. -/
namespace EncodedCountingColorMixerStripClasses
open Color.MedialNetwork
open CountingColorMixerStrip CountingColorMixerStripGraph EncodedCountingColorMixerStripCoordinates
set_option backward.isDefEq.respectTransparency false

theorem class_numeric (n : Nat) (d : RawDart n) :
    (rawClass n d).val=EncodedCountingColorMixerStrip.classTable.getD ((number n d/2)%16) 0 := by
  induction n with
  | zero => exact (show ∀d : Tile.D,(rawClass 0 d).val=
      EncodedCountingColorMixerStrip.classTable.getD ((number 0 d/2)%16) 0 by decide +kernel) d
  | succ n ih =>
    rcases d with d|d
    · exact ih d
    · rw [number_new]
      have hj := (finProdFinEquiv d).isLt
      have hm : ((32*(n+1)+(finProdFinEquiv d).val)/2)%16=(finProdFinEquiv d).val/2 := by omega
      rw [hm]
      exact (show ∀d : Tile.D,(CountingColorMixerBlock.classes d.1).val=
        EncodedCountingColorMixerStrip.classTable.getD ((finProdFinEquiv d).val/2) 0 by decide +kernel) d

theorem class_eq (n : Nat) (i : Fin (edgeCount n)) :
    (CountingColorMixerStripGraph.classes n i).val=EncodedCountingColorMixerStrip.classTable.getD (i.val%16) 0 := by
  have h := class_numeric n ((dartEnumeration n).symm (i,0))
  simp only [number,Equiv.apply_symm_apply] at h
  change _=EncodedCountingColorMixerStrip.classTable.getD (((0+2*i.val)/2)%16) 0 at h
  simpa only [CountingColorMixerStripGraph.classes,Nat.zero_add,Nat.mul_div_cancel_left _ (by omega : 0<2)] using h

theorem classes_length (n : Nat) : (EncodedCountingColorMixerStrip.classes n).length=edgeCount n := by
  simp [EncodedCountingColorMixerStrip.classes,edgeCount_eq]

theorem classes_lookup (n : Nat) (i : Fin (edgeCount n)) :
    (EncodedCountingColorMixerStrip.classes n).getD i.val 0=(CountingColorMixerStripGraph.classes n i).val := by
  rw [class_eq]
  have hi : i.val<16*(n+1) := by simpa only [edgeCount_eq] using i.isLt
  simp [EncodedCountingColorMixerStrip.classes,List.getD_map,hi]

#print axioms classes_lookup
end EncodedCountingColorMixerStripClasses
