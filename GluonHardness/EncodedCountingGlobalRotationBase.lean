import GluonHardness.EncodedCountingGlobalRotationCoordinates

namespace EncodedCountingGlobalRotationBase
open EncodedCountingGlobalRotation EncodedCountingGlobalRotationLocal
open EncodedCountingGlobalRotationCoordinates CountingGlobalRibbonCuts Color.MedialNetwork
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

theorem wheel_next (d : Dart 55) :
    wheelTable.getD (finProdFinEquiv d).val 0=(finProdFinEquiv (CountingWheelGraph.rotation d)).val := by
  exact (show ∀d : Dart 55,wheelTable.getD (finProdFinEquiv d).val 0=
    (finProdFinEquiv (CountingWheelGraph.rotation d)).val by decide +kernel) d

theorem base_wheel (N M r : Nat) (table : List (Nat×Nat)) (v : Fin N) (d : Dart 55) :
    baseNext (((N,M),table),r) (number N M r (.inl (v,d)))=
      number N M r (.inl (v,CountingWheelGraph.rotation d)) := by
  rw [number_wheel,number_wheel]
  have hd := (finProdFinEquiv d).isLt
  have hv := v.isLt
  have ha : 110*v.val+(finProdFinEquiv d).val<110*N := by omega
  have hq : (110*v.val+(finProdFinEquiv d).val)/110=v.val := by omega
  have hm : (110*v.val+(finProdFinEquiv d).val)%110=(finProdFinEquiv d).val := by omega
  simp only [baseNext,if_pos ha,hq,hm,wheel_next]
  omega

theorem base_chain (N M r : Nat) (table : List (Nat×Nat)) (e : Fin M) (d : Dart 37) :
    baseNext (((N,M),table),r) (number N M r (.inr (e,.inl (.inl d))))=
      globalize (((N,M),table),r) e.val (longPrev (2*r-1) (longNumber (2*r-1) (.inl (.inl d)))) := by
  rw [number_chain]
  have hd := (finProdFinEquiv d).isLt
  have he := e.isLt
  have ha : ¬110*N+74*e.val+(finProdFinEquiv d).val<110*N := by omega
  have hb : 110*N+74*e.val+(finProdFinEquiv d).val<110*N+74*M := by omega
  have hs : 110*N+74*e.val+(finProdFinEquiv d).val-110*N=74*e.val+(finProdFinEquiv d).val := by omega
  have hq : (74*e.val+(finProdFinEquiv d).val)/74=e.val := by omega
  have hm : (74*e.val+(finProdFinEquiv d).val)%74=(finProdFinEquiv d).val := by omega
  simp only [baseNext,if_neg ha,if_pos hb,hs,hq,hm,longNumber_left,leftNumber_chain]

theorem quotient_slot (L a i : Nat) (hp : 0<L) (hi : i<L) : (a*L+i)/L=a := by
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt hi,Nat.zero_add]

theorem remainder_slot (L a i : Nat) (hi : i<L) : (a*L+i)%L=i := by
  rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hi]

theorem base_left (N M r : Nat) (table : List (Nat×Nat)) (e : Fin M)
    (d : CountingColorMixerStrip.RawDart (2*r-1)) :
    baseNext (((N,M),table),r) (number N M r (.inr (e,.inl (.inr d))))=
      globalize (((N,M),table),r) e.val (longPrev (2*r-1) (longNumber (2*r-1) (.inl (.inr d)))) := by
  rw [number_left]
  let L:=stripSize (2*r-1)
  let i:=EncodedCountingColorMixerStripCoordinates.number (2*r-1) d
  have hi : i<L := EncodedCountingColorMixerStripCoordinates.number_bound _ d
  have hp : 0<L := by dsimp [L,stripSize]; omega
  have ha : ¬110*N+74*M+(2*e.val)*L+i<110*N := by omega
  have hb : ¬110*N+74*M+(2*e.val)*L+i<110*N+74*M := by omega
  have hs : 110*N+74*M+(2*e.val)*L+i-(110*N+74*M)=(2*e.val)*L+i := by omega
  have hq := quotient_slot L (2*e.val) i hp hi
  have hm := remainder_slot L (2*e.val) i hi
  change baseNext (((N,M),table),r) (110*N+74*M+(2*e.val)*L+i)=_
  dsimp only [L] at *
  simp only [baseNext,if_neg ha,if_neg hb,hs,hq,hm]
  have hd : 2*e.val/2=e.val := by omega
  have hs : 2*e.val%2=0 := by omega
  simp only [hd,hs,Nat.zero_mul,Nat.add_zero,longNumber_left,leftNumber_strip]
  rfl

theorem base_right (N M r : Nat) (table : List (Nat×Nat)) (e : Fin M)
    (d : CountingColorMixerStrip.RawDart (2*r-1)) :
    baseNext (((N,M),table),r) (number N M r (.inr (e,.inr d)))=
      globalize (((N,M),table),r) e.val (longPrev (2*r-1) (longNumber (2*r-1) (.inr d))) := by
  rw [number_right]
  let L:=stripSize (2*r-1)
  let i:=EncodedCountingColorMixerStripCoordinates.number (2*r-1) d
  have hi : i<L := EncodedCountingColorMixerStripCoordinates.number_bound _ d
  have hp : 0<L := by dsimp [L,stripSize]; omega
  have ha : ¬110*N+74*M+(2*e.val+1)*L+i<110*N := by omega
  have hb : ¬110*N+74*M+(2*e.val+1)*L+i<110*N+74*M := by omega
  have hs : 110*N+74*M+(2*e.val+1)*L+i-(110*N+74*M)=(2*e.val+1)*L+i := by omega
  have hq := quotient_slot L (2*e.val+1) i hp hi
  have hm := remainder_slot L (2*e.val+1) i hi
  change baseNext (((N,M),table),r) (110*N+74*M+(2*e.val+1)*L+i)=_
  dsimp only [L] at *
  simp only [baseNext,if_neg ha,if_neg hb,hs,hq,hm]
  have hd : (2*e.val+1)/2=e.val := by omega
  have hs : (2*e.val+1)%2=1 := by omega
  simp only [hd,hs,Nat.one_mul,longNumber_right,leftSize]
  rfl

theorem base_number (N M r : Nat) (table : List (Nat×Nat)) (d : D N M r) :
    baseNext (((N,M),table),r) (number N M r d)=number N M r (baseRotation N M r d) := by
  rcases d with ⟨v,d⟩|⟨e,(d|d)|d⟩
  · exact base_wheel N M r table v d
  · rw [base_chain,long_prev,globalize_number]; rfl
  · rw [base_left,long_prev,globalize_number]; rfl
  · rw [base_right,long_prev,globalize_number]; rfl

end EncodedCountingGlobalRotationBase
