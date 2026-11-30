import GluonHardness.CountingGlobalGraphCore
import GluonHardness.EncodedCountingColorMixerStripCoordinates

/-! Exact attachment of the four numerical strip terminals. -/
namespace CountingGlobalGraphTerminals
open CountingColorMixerStrip CountingColorMixerStripGraph
open EncodedCountingColorMixerStripCoordinates CountingGlobalGraphCore
set_option backward.isDefEq.respectTransparency false

def terminalVertex (r : Nat) (hr : 0<r) (i : Fin 4) : Fin (CountingColorMixerStripGraph.vertexCount (2*r-1)) :=
  (finCongr (CountingStripTerminals.strip_size r hr)).symm (CountingStripTerminals.terminal r hr i)

theorem terminal_split (r : Nat) (hr : 0<r) (i : Fin 4) :
    CountingStripTerminals.stripEquiv r hr (terminalVertex r hr i)=Sum.inl i := by
  simp only [CountingStripTerminals.stripEquiv,terminalVertex,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact CountingStripTerminals.split_join r hr (.inl i)

theorem input_left_vertex (r : Nat) (hr : 0<r) :
    vertexEnumeration (2*r-1) (label (2*r-1) (flip (2*r-1) (input (2*r-1))))=terminalVertex r hr 0 := by
  apply Fin.ext
  change vertexNumber _ _=0
  exact input_flip_label _

theorem input_right_vertex (r : Nat) (hr : 0<r) :
    vertexEnumeration (2*r-1) (label (2*r-1) (input (2*r-1)))=terminalVertex r hr 1 := by
  apply Fin.ext
  change vertexNumber _ _=1
  exact input_label _

theorem output_left_vertex (r : Nat) (hr : 0<r) :
    vertexEnumeration (2*r-1) (label (2*r-1) (output (2*r-1)))=terminalVertex r hr 2 := by
  apply Fin.ext
  change vertexNumber _ _=12*r-1
  rw [output_label]
  omega

theorem output_right_vertex (r : Nat) (hr : 0<r) :
    vertexEnumeration (2*r-1) (label (2*r-1) (flip (2*r-1) (output (2*r-1))))=terminalVertex r hr 3 := by
  apply Fin.ext
  change vertexNumber _ _=12*r-4
  rw [output_flip_label]
  omega

theorem strip_terminal (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (d : Fin M × Fin 2) (i : Fin 4) : stripLabel ι r hr d (terminalVertex r hr i)=terminalLabel ι r d i := by
  simp only [stripLabel,terminal_split,Sum.elim_inl]

theorem strip_interior (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (d : Fin M × Fin 2) (i : Fin (12*r-2)) :
    stripLabel ι r hr d ((CountingStripTerminals.stripEquiv r hr).symm (.inr i))=.inr (.inr (d,i)) := by
  simp only [stripLabel,Equiv.apply_symm_apply,Sum.elim_inr]

#print axioms strip_terminal
#print axioms output_left_vertex
end CountingGlobalGraphTerminals
