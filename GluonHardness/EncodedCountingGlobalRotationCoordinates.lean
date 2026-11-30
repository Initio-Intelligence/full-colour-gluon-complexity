import GluonHardness.EncodedCountingGlobalRotationLocal
import GluonHardness.CountingGlobalRibbonEnumeration
import GluonHardness.EncodedCountingGlobalGraphCoordinates

namespace EncodedCountingGlobalRotationCoordinates
open EncodedCountingGlobalRotation EncodedCountingGlobalRotationLocal
open CountingGlobalRibbonCuts Color.MedialNetwork
open EncodedCountingColorMixerStripCoordinates
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def number (N M r : Nat) (d : D N M r) : Nat :=
  (finProdFinEquiv (CountingGlobalRibbonEnumeration.dartEnumeration N M r d)).val

theorem number_wheel (N M r : Nat) (v : Fin N) (d : Dart 55) :
    number N M r (.inl (v,d))=110*v.val+(finProdFinEquiv d).val := by
  unfold number
  rw [CountingGlobalRibbonEnumeration.wheel]
  change d.2.val+2*(CountingGlobalGraphCore.edgeEnumeration N M r (.inl (v,d.1))).val=_
  rw [EncodedCountingGlobalGraphCoordinates.edge_wheel]
  change _=110*v.val+(d.2.val+2*d.1.val)
  ring

theorem number_chain (N M r : Nat) (e : Fin M) (d : Dart 37) :
    number N M r (.inr (e,.inl (.inl d)))=110*N+74*e.val+(finProdFinEquiv d).val := by
  unfold number
  rw [CountingGlobalRibbonEnumeration.chain]
  change d.2.val+2*(CountingGlobalGraphCore.edgeEnumeration N M r (.inr (.inl (e,d.1)))).val=_
  rw [EncodedCountingGlobalGraphCoordinates.edge_chain]
  change _=110*N+74*e.val+(d.2.val+2*d.1.val)
  ring

theorem number_left (N M r : Nat) (e : Fin M) (d : CountingColorMixerStrip.RawDart (2*r-1)) :
    number N M r (.inr (e,.inl (.inr d)))=
      110*N+74*M+(2*e.val)*stripSize (2*r-1)+EncodedCountingColorMixerStripCoordinates.number (2*r-1) d := by
  unfold number
  rw [CountingGlobalRibbonEnumeration.leftStrip]
  change (CountingColorMixerStripGraph.dartEnumeration (2*r-1) d).2.val+2*
    (CountingGlobalGraphCore.edgeEnumeration N M r (.inr (.inr ((e,0),
      (CountingColorMixerStripGraph.dartEnumeration (2*r-1) d).1)))).val=_
  rw [EncodedCountingGlobalGraphCoordinates.edge_strip]
  change _=110*N+74*M+(2*e.val)*stripSize (2*r-1)+
    ((CountingColorMixerStripGraph.dartEnumeration (2*r-1) d).2.val+
      2*(CountingColorMixerStripGraph.dartEnumeration (2*r-1) d).1.val)
  simp only [finProdFinEquiv,Equiv.coe_fn_mk,Fin.val_mk,Fin.val_zero,Nat.zero_add,
    EncodedCountingGlobalGraph.stripEdges,stripSize]
  ring

theorem number_right (N M r : Nat) (e : Fin M) (d : CountingColorMixerStrip.RawDart (2*r-1)) :
    number N M r (.inr (e,.inr d))=
      110*N+74*M+(2*e.val+1)*stripSize (2*r-1)+EncodedCountingColorMixerStripCoordinates.number (2*r-1) d := by
  unfold number
  rw [CountingGlobalRibbonEnumeration.rightStrip]
  change (CountingColorMixerStripGraph.dartEnumeration (2*r-1) d).2.val+2*
    (CountingGlobalGraphCore.edgeEnumeration N M r (.inr (.inr ((e,1),
      (CountingColorMixerStripGraph.dartEnumeration (2*r-1) d).1)))).val=_
  rw [EncodedCountingGlobalGraphCoordinates.edge_strip]
  change _=110*N+74*M+(2*e.val+1)*stripSize (2*r-1)+
    ((CountingColorMixerStripGraph.dartEnumeration (2*r-1) d).2.val+
      2*(CountingColorMixerStripGraph.dartEnumeration (2*r-1) d).1.val)
  simp only [finProdFinEquiv,Equiv.coe_fn_mk,Fin.val_mk,Fin.val_one,
    EncodedCountingGlobalGraph.stripEdges,stripSize]
  ring

theorem globalize_number (N M r : Nat) (table : List (Nat×Nat)) (e : Fin M)
    (d : CountingLongEdgeRibbon.D (2*r-1)) :
    globalize (((N,M),table),r) e.val (longNumber (2*r-1) d)=number N M r (.inr (e,d)) := by
  rcases d with (d|d)|d
  · have hd := (finProdFinEquiv d).isLt
    simp only [longNumber_left,leftNumber_chain,globalize,if_pos hd,number_chain]
  · have hd : EncodedCountingColorMixerStripCoordinates.number (2*r-1) d<stripSize (2*r-1) :=
      number_bound _ d
    simp only [longNumber_left,leftNumber_strip,globalize,
      if_neg (by omega : ¬74+EncodedCountingColorMixerStripCoordinates.number (2*r-1) d<74),
      Nat.add_sub_cancel_left,Nat.div_eq_of_lt hd,Nat.mod_eq_of_lt hd,Nat.add_zero,number_left]
  · have hd : EncodedCountingColorMixerStripCoordinates.number (2*r-1) d<stripSize (2*r-1) :=
      number_bound _ d
    have hp : 0<stripSize (2*r-1) := by unfold stripSize; omega
    have hs : leftSize (2*r-1)+EncodedCountingColorMixerStripCoordinates.number (2*r-1) d-74=
        stripSize (2*r-1)+EncodedCountingColorMixerStripCoordinates.number (2*r-1) d := by unfold leftSize; omega
    have hq : (stripSize (2*r-1)+EncodedCountingColorMixerStripCoordinates.number (2*r-1) d)/stripSize (2*r-1)=1 := by
      rw [Nat.add_div_left _ hp,Nat.div_eq_of_lt hd]
    have hm : (stripSize (2*r-1)+EncodedCountingColorMixerStripCoordinates.number (2*r-1) d)%stripSize (2*r-1)=
        EncodedCountingColorMixerStripCoordinates.number (2*r-1) d := by
      rw [Nat.add_mod_left,Nat.mod_eq_of_lt hd]
    simp only [longNumber_right,globalize,
      if_neg (by unfold leftSize; omega : ¬leftSize (2*r-1)+EncodedCountingColorMixerStripCoordinates.number (2*r-1) d<74),
      hs,hq,hm,number_right]

end EncodedCountingGlobalRotationCoordinates
