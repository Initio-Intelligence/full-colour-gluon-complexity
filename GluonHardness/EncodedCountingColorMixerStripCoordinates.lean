import GluonHardness.EncodedCountingColorMixerStrip
import GluonHardness.CountingColorMixerStripGraph

/-! Exact coordinates of the recursive strip in the emitted numeric tables. -/
namespace EncodedCountingColorMixerStripCoordinates
open Color.MedialNetwork
open CountingColorMixerStrip CountingColorMixerStripGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def number (n : Nat) (d : RawDart n) : Nat := (finProdFinEquiv (dartEnumeration n d)).val
def vertexNumber (n : Nat) (v : RawVertex n) : Nat := (vertexEnumeration n v).val

theorem number_old (n : Nat) (d : RawDart n) : number (n+1) (.inl d)=number n d := rfl

theorem number_new (n : Nat) (d : Tile.D) : number (n+1) (.inr d)=32*(n+1)+(finProdFinEquiv d).val := by
  rcases d with ⟨i,s⟩
  change s.val+2*(edgeCount n+i.val)=32*(n+1)+(s.val+2*i.val)
  rw [edgeCount_eq]; ring

theorem number_bound (n : Nat) (d : RawDart n) : number n d<32*(n+1) := by
  have h := (finProdFinEquiv (dartEnumeration n d)).isLt
  change number n d<edgeCount n*2 at h
  rw [edgeCount_eq] at h
  omega

theorem vertexNumber_old (n : Nat) (v : RawVertex n) : vertexNumber (n+1) (.inl v)=vertexNumber n v := rfl

theorem vertexNumber_new (n : Nat) (v : Fin 6) : vertexNumber (n+1) (.inr v)=8+6*n+v.val := by
  change vertexCount n+v.val=_
  rw [vertexCount_eq]

theorem output_number (n : Nat) : number n (output n)=32*n+19 := by
  cases n with
  | zero => rfl
  | succ n => rw [output,number_new]; rfl

theorem output_flip_number (n : Nat) : number n (flip n (output n))=32*n+18 := by
  cases n with
  | zero => rfl
  | succ n => change number (n+1) (.inr (Tile.flip Tile.output))=_; rw [number_new]; rfl

theorem input_number (n : Nat) : number n (input n)=1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem output_label (n : Nat) : vertexNumber n (label n (output n))=6*n+5 := by
  cases n with
  | zero => rfl
  | succ n =>
    change vertexNumber (n+1) (.inr (3 : Fin 6))=_
    rw [vertexNumber_new]; omega

theorem output_flip_label (n : Nat) : vertexNumber n (label n (flip n (output n)))=6*n+2 := by
  cases n with
  | zero => rfl
  | succ n =>
    change vertexNumber (n+1) (.inr (0 : Fin 6))=_
    rw [vertexNumber_new]; omega

theorem input_label (n : Nat) : vertexNumber n (label n (input n))=1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem input_flip_label (n : Nat) : vertexNumber n (label n (flip n (input n)))=0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

#print axioms output_number
#print axioms output_label
end EncodedCountingColorMixerStripCoordinates
