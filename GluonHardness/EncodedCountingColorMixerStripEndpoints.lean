import GluonHardness.EncodedCountingColorMixerStripCoordinates

/-! Exact literal endpoint and terminal-label correspondence. -/
namespace EncodedCountingColorMixerStripEndpoints
open Color.MedialNetwork
open CountingColorMixerStrip CountingColorMixerStripGraph EncodedCountingColorMixerStripCoordinates
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def localLabel (d : Nat) : Nat :=
  if d%2=0 then EncodedCountingColorMixerStrip.leftTable.getD (d/2) 0
  else EncodedCountingColorMixerStrip.rightTable.getD (d/2) 0

theorem localLabel_eq (d : Tile.D) : localLabel (finProdFinEquiv d).val=(Tile.label d).val :=
  (show ∀d : Tile.D,localLabel (finProdFinEquiv d).val=(Tile.label d).val by decide +kernel) d

theorem addedLabel_numeric (n : Nat) (v : Fin 8) :
    vertexNumber (n+1) (addedLabel (label n (output n)) (label n (flip n (output n))) v)=
      EncodedCountingColorMixerStrip.vertex (n+1) v.val := by
  refine Fin.cases ?_ (fun v=>Fin.cases ?_ (fun v=>?_) v) v
  · change vertexNumber (n+1) (.inl (label n (output n)))=_
    rw [vertexNumber_old,output_label]
    simp [EncodedCountingColorMixerStrip.vertex]; omega
  · change vertexNumber (n+1) (.inl (label n (flip n (output n))))=_
    rw [vertexNumber_old,output_flip_label]
    simp [EncodedCountingColorMixerStrip.vertex]; omega
  · change vertexNumber (n+1) (.inr v)=_
    rw [vertexNumber_new]
    simp [EncodedCountingColorMixerStrip.vertex,Fin.val_succ]
    omega

theorem label_numeric (n : Nat) (d : RawDart n) :
    vertexNumber n (label n d)=EncodedCountingColorMixerStrip.vertex
      (number n d/32) (localLabel (number n d%32)) := by
  induction n with
  | zero => exact (show ∀d : Tile.D,vertexNumber 0 (label 0 d)=
      EncodedCountingColorMixerStrip.vertex (number 0 d/32) (localLabel (number 0 d%32)) by decide +kernel) d
  | succ n ih =>
    rcases d with d|d
    · exact ih d
    · change vertexNumber (n+1) (addedLabel _ _ (Tile.label d))=_
      rw [addedLabel_numeric,number_new]
      have hj := (finProdFinEquiv d).isLt
      have hd : (32*(n+1)+(finProdFinEquiv d).val)/32=n+1 := by omega
      have hm : (32*(n+1)+(finProdFinEquiv d).val)%32=(finProdFinEquiv d).val := by omega
      rw [hd,hm,localLabel_eq]

theorem numbered_label (n : Nat) (d : Dart (edgeCount n)) :
    (vertexLabel n d).val=EncodedCountingColorMixerStrip.vertex
      ((finProdFinEquiv d).val/32) (localLabel ((finProdFinEquiv d).val%32)) := by
  simpa only [vertexLabel,vertexNumber,number,Equiv.apply_symm_apply] using
    label_numeric n ((dartEnumeration n).symm d)

theorem local_left (i : Nat) : localLabel ((2*i)%32)=EncodedCountingColorMixerStrip.leftTable.getD (i%16) 0 := by
  have hm : (2*i)%32=2*(i%16) := by omega
  rw [hm]
  have hi : i%16<16 := Nat.mod_lt _ (by omega)
  generalize i%16=k at *
  interval_cases k <;> rfl

theorem local_right (i : Nat) : localLabel ((1+2*i)%32)=EncodedCountingColorMixerStrip.rightTable.getD (i%16) 0 := by
  have hm : (1+2*i)%32=1+2*(i%16) := by omega
  rw [hm]
  have hi : i%16<16 := Nat.mod_lt _ (by omega)
  generalize i%16=k at *
  interval_cases k <;> rfl

theorem edge_eq (n : Nat) (i : Fin (edgeCount n)) :
    EncodedCountingColorMixerStrip.edge i.val=((graph n).left i |>.val,(graph n).right i |>.val) := by
  change _=((vertexLabel n (i,0)).val,(vertexLabel n (i,1)).val)
  rw [numbered_label,numbered_label]
  change _=(EncodedCountingColorMixerStrip.vertex ((0+2*i.val)/32) (localLabel ((0+2*i.val)%32)),
    EncodedCountingColorMixerStrip.vertex ((1+2*i.val)/32) (localLabel ((1+2*i.val)%32)))
  simp only [Nat.zero_add]
  rw [local_left,local_right]
  have hl : 2*i.val/32=i.val/16 := by omega
  have hr : (1+2*i.val)/32=i.val/16 := by omega
  rw [hl,hr]
  rfl

theorem edges_length (n : Nat) : (EncodedCountingColorMixerStrip.edges n).length=edgeCount n := by
  simp [EncodedCountingColorMixerStrip.edges,edgeCount_eq]

theorem edges_lookup (n : Nat) (i : Fin (edgeCount n)) :
    (EncodedCountingColorMixerStrip.edges n).getD i.val (0,0)=
      ((graph n).left i |>.val,(graph n).right i |>.val) := by
  rw [←edge_eq]
  have hi : i.val<16*(n+1) := by simpa only [edgeCount_eq] using i.isLt
  simp [EncodedCountingColorMixerStrip.edges,List.getD_map,hi]

theorem terminals_eq (n : Nat) : EncodedCountingColorMixerStrip.terminals n=
    ((finProdFinEquiv (inputDart n)).val,(finProdFinEquiv (outputDart n)).val) := by
  exact Prod.ext (input_number n).symm (output_number n).symm

#print axioms edges_lookup
#print axioms terminals_eq
end EncodedCountingColorMixerStripEndpoints
