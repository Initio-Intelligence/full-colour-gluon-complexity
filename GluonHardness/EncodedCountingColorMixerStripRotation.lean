import GluonHardness.EncodedCountingColorMixerStripCoordinates
import GluonHardness.EncodedCountingColorMixerStripArithmetic

/-! The emitted binary successor table is exactly the verified strip rotation. -/
namespace EncodedCountingColorMixerStripRotation
open Color.MedialNetwork
open CountingColorMixerStrip CountingColorMixerStripGraph
open EncodedCountingColorMixerStripCoordinates EncodedCountingColorMixerStripArithmetic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem number_injective (n : Nat) : Function.Injective (number n) := by
  intro d e he
  exact (dartEnumeration n).injective (finProdFinEquiv.injective (Fin.ext he))

theorem number_swap (n : Nat) (a b d : RawDart n) :
    number n (Equiv.swap a b d)=swapNumber (number n a) (number n b) (number n d) := by
  by_cases hda : d=a
  · subst d
    simp [swapNumber]
  by_cases hdb : d=b
  · subst d
    simp [swapNumber,(number_injective n).ne hda]
  simp [Equiv.swap_apply_def,swapNumber,hda,hdb,(number_injective n).ne hda,(number_injective n).ne hdb]

theorem output_next_number (n : Nat) : number n (rotation n (output n))=32*n+25 := by
  cases n with
  | zero => rfl
  | succ n =>
    have hu : Tile.rotation Tile.output≠Tile.flip Tile.input := by decide +kernel
    have hv : Tile.rotation Tile.output≠Tile.rotation Tile.input := by decide +kernel
    change number (n+1) (Equiv.swap (.inl (flip n (output n))) (.inr (Tile.rotation Tile.input))
      (Equiv.swap (.inl (rotation n (output n))) (.inr (Tile.flip Tile.input))
        (.inr (Tile.rotation Tile.output))))=_
    simp only [Equiv.swap_apply_def,Sum.inr.injEq,Sum.inr_ne_inl,ite_false,hu,hv]
    rw [number_new]
    rfl

theorem rotation_numeric (n : Nat) (d : RawDart n) :
    number n (rotation n d)=EncodedCountingColorMixerStrip.next n (number n d) := by
  induction n with
  | zero =>
    exact (show ∀d : Tile.D,number 0 (rotation 0 d)=EncodedCountingColorMixerStrip.next 0 (number 0 d)
      by decide +kernel) d
  | succ n ih =>
    rcases d with d|d
    · change number (n+1) (Equiv.swap (.inl (flip n (output n))) (.inr (Tile.rotation Tile.input))
        (Equiv.swap (.inl (rotation n (output n))) (.inr (Tile.flip Tile.input)) (.inl (rotation n d))))=_
      rw [number_swap,number_swap,number_old,number_new,number_old,number_new,number_old,
        output_flip_number,output_next_number,ih,number_old]
      change swapNumber (32*n+18) (32*(n+1)+8)
        (swapNumber (32*n+25) (32*(n+1)+0) (EncodedCountingColorMixerStrip.next n (number n d)))=_
      simpa only [Nat.add_zero] using (next_old n (number n d) (number_bound n d)).symm
    · change number (n+1) (Equiv.swap (.inl (flip n (output n))) (.inr (Tile.rotation Tile.input))
        (Equiv.swap (.inl (rotation n (output n))) (.inr (Tile.flip Tile.input)) (.inr (Tile.rotation d))))=_
      rw [number_swap,number_swap,number_old,number_new,number_old,number_new,number_new,
        output_flip_number,output_next_number,number_new]
      have ht : ∀d : Tile.D,(finProdFinEquiv (Tile.rotation d)).val=
          EncodedCountingColorMixerStrip.nextTable.getD (finProdFinEquiv d).val 0 := by decide +kernel
      rw [ht d]
      change swapNumber (32*n+18) (32*(n+1)+8)
        (swapNumber (32*n+25) (32*(n+1)+0)
          (32*(n+1)+EncodedCountingColorMixerStrip.nextTable.getD (finProdFinEquiv d).val 0))=_
      simpa only [Nat.add_zero] using (next_new n (finProdFinEquiv d)).symm

theorem rotation_length (n : Nat) : (EncodedCountingColorMixerStrip.rotation n).length=32*(n+1) := by
  simp [EncodedCountingColorMixerStrip.rotation]

theorem rotation_lookup (n : Nat) (d : Dart (edgeCount n)) :
    (EncodedCountingColorMixerStrip.rotation n).getD (finProdFinEquiv d).val 0=
      (finProdFinEquiv ((ribbon n).rotation d)).val := by
  obtain ⟨d,rfl⟩ := (dartEnumeration n).surjective d
  change (EncodedCountingColorMixerStrip.rotation n).getD (finProdFinEquiv (dartEnumeration n d)).val 0=
    (finProdFinEquiv (standardRotation n (dartEnumeration n d))).val
  rw [←enumeration_rotation]
  change (EncodedCountingColorMixerStrip.rotation n).getD (number n d) 0=number n (rotation n d)
  rw [rotation_numeric]
  simp [EncodedCountingColorMixerStrip.rotation,List.getD_map,number_bound]

#print axioms rotation_lookup
end EncodedCountingColorMixerStripRotation
