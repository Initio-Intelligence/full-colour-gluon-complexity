import GluonHardness.EncodedCountingGlobalRotationCoordinates
import GluonHardness.EncodedCountingGlobalRotationSplice

/-! Executed cut codes are exactly the selected actual global dart positions. -/
namespace EncodedCountingGlobalRotationCuts
open EncodedCountingGlobalRotation EncodedCountingGlobalRotationLocal
open EncodedCountingGlobalRotationCoordinates CountingGlobalRibbonCuts
open CoalitionRibbonSplice Color.MedialNetwork
open SourceCountingReduction.EncodedCoalitionInputSemantics
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem input_flip_number (n : Nat) : EncodedCountingColorMixerStripCoordinates.number n
    (CountingColorMixerStrip.flip n (CountingColorMixerStrip.input n))=0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem front_number (n : Nat) (s : Fin 2) :
    longNumber n (CountingLongEdgePorts.front n s)=if s=0 then 74 else leftSize n+1 := by
  fin_cases s
  · change 74+EncodedCountingColorMixerStripCoordinates.number n
      (CountingColorMixerStrip.flip n (CountingColorMixerStrip.input n))=74
    rw [input_flip_number,Nat.add_zero]
  · change leftSize n+EncodedCountingColorMixerStripCoordinates.number n
      (CountingColorMixerStrip.flip n (CountingColorMixerStrip.flip n (CountingColorMixerStrip.input n)))=_
    rw [CountingColorMixerStrip.flip_involutive,EncodedCountingColorMixerStripCoordinates.input_number]
    rfl

theorem flipped_front_number (n : Nat) (s : Fin 2) :
    longNumber n (CountingLongEdgeRibbon.flip n (CountingLongEdgePorts.front n s))=
      if s=0 then 75 else leftSize n := by
  unfold CountingLongEdgePorts.front
  rw [CountingLongEdgePorts.flip_involutive]
  fin_cases s
  · change 74+EncodedCountingColorMixerStripCoordinates.number n (CountingColorMixerStrip.input n)=75
    rw [EncodedCountingColorMixerStripCoordinates.input_number]
  · change leftSize n+EncodedCountingColorMixerStripCoordinates.number n
      (CountingColorMixerStrip.flip n (CountingColorMixerStrip.input n))=leftSize n
    rw [input_flip_number,Nat.add_zero]

theorem back_number (n : Nat) (s : Fin 2) :
    longNumber n (CountingLongEdgePorts.back n s)=longNext n (if s=0 then 75 else leftSize n) := by
  change longNumber n (CountingLongEdgeRibbon.rotation n
    (CountingLongEdgeRibbon.flip n (CountingLongEdgePorts.front n s)))=_
  rw [long_rotation,flipped_front_number]

theorem front_eq (ι : Incidence N M) (r : Nat) (e : Fin M) (s : Fin 2) :
    front (input ι,r) (2*e.val+s.val)=
      number N M r (.inr (e,CountingLongEdgePorts.front (2*r-1) s)) := by
  rw [←globalize_number N M r (input ι).2 e]
  unfold EncodedCountingGlobalRotation.front
  have hd : (2*e.val+s.val)/2=e.val := by omega
  have hm : (2*e.val+s.val)%2=s.val := by omega
  rw [hd,hm,front_number]
  fin_cases s <;> rfl

theorem back_eq (ι : Incidence N M) (r : Nat) (e : Fin M) (s : Fin 2) :
    back (input ι,r) (2*e.val+s.val)=
      number N M r (.inr (e,CountingLongEdgePorts.back (2*r-1) s)) := by
  rw [←globalize_number N M r (input ι).2 e]
  unfold EncodedCountingGlobalRotation.back
  have hd : (2*e.val+s.val)/2=e.val := by omega
  have hm : (2*e.val+s.val)%2=s.val := by omega
  rw [hd,hm,back_number]
  fin_cases s <;> rfl

theorem cutCode_eq (ι : Incidence N M) (r : Nat) (hr : 0<r) (q : CountingCoarseBoundary.Cut N M) :
    cutCode (input ι,r) (CountingCoarseEnumeration.enumeration N M q).val=
      EncodedCountingGlobalRotationSplice.number N M r (CountingGlobalRibbonCuts.enumeration N M r hr q).val := by
  rcases q with ⟨v,p⟩|⟨e,s⟩|⟨e,s⟩
  · rw [CountingCoarseEnumeration.wheel]
    unfold cutCode
    simp only [show (input ι).1=(N,M) from rfl]
    rw [ite_eq_left (show 3*v.val+p.val<3*N by omega)]
    have hd : (3*v.val+p.val)/3=v.val := by omega
    have hm : (3*v.val+p.val)%3=p.val := by omega
    rw [hd,hm]
    change v.val*110+wheelCut.getD p.val 0=number N M r (.inl (v,CountingWheelCuts.cut p))
    rw [number_wheel]
    have he : ∀p : Fin 3,wheelCut.getD p.val 0=(finProdFinEquiv (CountingWheelCuts.cut p)).val := by decide +kernel
    rw [he]; omega
  · rw [CountingCoarseEnumeration.front]
    unfold cutCode
    simp only [show (input ι).1=(N,M) from rfl]
    rw [ite_eq_right (show ¬3*N+2*e.val+s.val<3*N by omega),
      ite_eq_left (show 3*N+2*e.val+s.val<3*N+2*M by omega)]
    have he : 3*N+2*e.val+s.val-3*N=2*e.val+s.val := by omega
    rw [he,front_eq]
    fin_cases s <;> rfl
  · rw [CountingCoarseEnumeration.back]
    unfold cutCode
    simp only [show (input ι).1=(N,M) from rfl]
    rw [ite_eq_right (show ¬3*N+2*M+2*e.val+s.val<3*N by omega),
      ite_eq_right (show ¬3*N+2*M+2*e.val+s.val<3*N+2*M by omega)]
    have he : 3*N+2*M+2*e.val+s.val-(3*N+2*M)=2*e.val+s.val := by omega
    rw [he,back_eq]
    fin_cases s <;> rfl

#print axioms cutCode_eq
end EncodedCountingGlobalRotationCuts
