import GluonHardness.EncodedCountingGlobalRotationTables
import GluonHardness.EncodedCountingColorMixerStripRotation
import GluonHardness.CountingLongEdgePorts

/-! The numeric two-gluing program realizes the literal long-edge rotation and
its inverse, including the mirrored right strip. -/
namespace EncodedCountingGlobalRotationLocal
open EncodedCountingGlobalRotation EncodedCountingGlobalRotationTables
open EncodedCountingColorMixerStripCoordinates CountingLongEdgeRibbon
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def stripCode (n : Nat) : S.D n ≃ Fin (stripSize n) :=
  ((CountingColorMixerStripGraph.dartEnumeration n).trans finProdFinEquiv).trans
    (finCongr (by rw [CountingColorMixerStripGraph.edgeCount_eq]; unfold stripSize; omega))
def leftCode (n : Nat) : LeftD n ≃ Fin (leftSize n) :=
  (Equiv.sumCongr finProdFinEquiv (stripCode n)).trans finSumFinEquiv
def longCode (n : Nat) : D n ≃ Fin (longSize n) :=
  (Equiv.sumCongr (leftCode n) (stripCode n)).trans finSumFinEquiv
def leftNumber (n : Nat) (d : LeftD n) : Nat := (leftCode n d).val
def longNumber (n : Nat) (d : D n) : Nat := (longCode n d).val

theorem stripCode_number (n : Nat) (d : S.D n) : (stripCode n d).val=number n d := rfl
theorem leftNumber_chain (n : Nat) (d : C.D) : leftNumber n (.inl d)=(finProdFinEquiv d).val := rfl
theorem leftNumber_strip (n : Nat) (d : S.D n) : leftNumber n (.inr d)=74+number n d := rfl
theorem longNumber_left (n : Nat) (d : LeftD n) : longNumber n (.inl d)=leftNumber n d := rfl
theorem longNumber_right (n : Nat) (d : S.D n) : longNumber n (.inr d)=leftSize n+number n d := rfl
theorem leftNumber_injective (n : Nat) : Function.Injective (leftNumber n) :=
  Fin.val_injective.comp (leftCode n).injective
theorem longNumber_injective (n : Nat) : Function.Injective (longNumber n) :=
  Fin.val_injective.comp (longCode n).injective

theorem chain_next (d : C.D) : (finProdFinEquiv (C.rotation d)).val=chainTable.getD (finProdFinEquiv d).val 0 := by
  exact (show ∀d : C.D,(finProdFinEquiv (C.rotation d)).val=
    chainTable.getD (finProdFinEquiv d).val 0 by decide +kernel) d

theorem strip_table (n : Nat) (d : S.D n) :
    (EncodedCountingColorMixerStrip.rotation n).getD (number n d) 0=number n (S.rotation n d) := by
  rw [EncodedCountingColorMixerStripRotation.rotation_numeric]
  simp [EncodedCountingColorMixerStrip.rotation,number_bound]

theorem strip_prev (n : Nat) (d : S.D n) :
    stripPrev n (number n d)=number n ((S.rotation n).symm d) := by
  exact inverse_lookup (stripCode n) (S.rotation n) (EncodedCountingColorMixerStrip.rotation n)
    (EncodedCountingColorMixerStripRotation.rotation_length n) (strip_table n) d

theorem strip_inverse_number (n : Nat) (d : S.D n) :
    number n ((S.rotation n)⁻¹ d)=stripPrev n (number n d) := (strip_prev n d).symm

theorem strip_flip_twice (n : Nat) (d : S.D n) : (S.flip n) ((S.flip n) d)=d :=
  CountingColorMixerStrip.flip_involutive n d

theorem left_rotation (n : Nat) (d : LeftD n) :
    leftNumber n (leftRotation n d)=leftNext n (leftNumber n d) := by
  unfold leftRotation CountingRibbonAmalgamation.edgeGlue CountingColorMixerGluing.rotation
  simp only [Equiv.Perm.mul_apply]
  rw [number_swap (leftNumber n) (leftNumber_injective n),
    number_swap (leftNumber n) (leftNumber_injective n)]
  simp only [leftNumber_chain,leftNumber_strip,chain_next,
    EncodedCountingColorMixerStripRotation.rotation_numeric,output_number,output_flip_number]
  have hc : (finProdFinEquiv C.left).val=23 := rfl
  have hf : (finProdFinEquiv (C.flip C.left)).val=22 := rfl
  rw [hc,hf]
  rcases d with d|d
  · have hd := (finProdFinEquiv d).isLt
    simp only [Equiv.sumCongr_apply,Sum.map_inl,leftNumber_chain,chain_next,leftNext,if_pos hd]
  · simp only [Equiv.sumCongr_apply,Sum.map_inr,leftNumber_strip,
      EncodedCountingColorMixerStripRotation.rotation_numeric,leftNext,
      if_neg (by omega : ¬74+number n d<74),Nat.add_sub_cancel_left]

theorem long_rotation (n : Nat) (d : D n) :
    longNumber n (CountingLongEdgeRibbon.rotation n d)=longNext n (longNumber n d) := by
  unfold CountingLongEdgeRibbon.rotation CountingRibbonAmalgamation.edgeGlue CountingColorMixerGluing.rotation
  simp only [Equiv.Perm.mul_apply]
  rw [number_swap (longNumber n) (longNumber_injective n),
    number_swap (longNumber n) (longNumber_injective n)]
  simp only [longNumber_left,longNumber_right,left_rotation,
    strip_flip_twice,output_number,strip_inverse_number,output_flip_number]
  have hc : leftNumber n (.inl C.right)=58 := rfl
  have hf : leftNumber n (leftFlip n (.inl C.right))=59 := rfl
  rw [hc,hf]
  rcases d with d|d
  · have hd : leftNumber n d<leftSize n := (leftCode n d).isLt
    simp only [Equiv.sumCongr_apply,Sum.map_inl,longNumber_left,left_rotation,longNext,if_pos hd]
  · simp only [Equiv.sumCongr_apply,Sum.map_inr,longNumber_right,strip_inverse_number,longNext,
      if_neg (by omega : ¬leftSize n+number n d<leftSize n),Nat.add_sub_cancel_left]

theorem longTable_length (n : Nat) : (longTable n).length=longSize n := by simp [longTable]
theorem long_table (n : Nat) (d : D n) :
    (longTable n).getD (longNumber n d) 0=longNumber n (CountingLongEdgeRibbon.rotation n d) := by
  rw [long_rotation]
  have hd : longNumber n d<longSize n := (longCode n d).isLt
  simp [longTable,hd]

theorem long_prev (n : Nat) (d : D n) :
    longPrev n (longNumber n d)=longNumber n ((CountingLongEdgeRibbon.rotation n).symm d) :=
  inverse_lookup (longCode n) (CountingLongEdgeRibbon.rotation n) (longTable n)
    (longTable_length n) (long_table n) d

end EncodedCountingGlobalRotationLocal
