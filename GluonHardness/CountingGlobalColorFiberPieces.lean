import GluonHardness.CountingGlobalColorFiber
import GluonHardness.CountingGlobalGraphTerminals
import GluonHardness.CountingLiteralNetwork

/-! Boundary-compatible numbered strip fibers in the literal global graph. -/
noncomputable section
namespace CountingGlobalColorFiber
open CountingGlobalGraphCore CountingGlobalGraphTerminals
open CountingColorMixerStripCounting
set_option maxHeartbeats 1000000

def wheelBoundary (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) : CountingProjectedNetwork.Boundary N M :=
  fun w d=>(w.1 (wheelPort ι d 0).1 (wheelPort ι d 0).2,
    w.1 (wheelPort ι d 1).1 (wheelPort ι d 1).2)

theorem wheelBoundary_state (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3))
    (w : CountingWheelPartition.Config N) (d : Fin M × Fin 2) :
    decide ((wheelBoundary ι w d).1=(wheelBoundary ι w d).2)=CountingWheelPartition.states w (ι d).1 := by
  have h := CountingWheelPartition.port_state w (ι d).1 (ι d).2
  rcases d with ⟨e,s⟩
  fin_cases s
  · exact h
  · change decide (w.1 (ι (e,1)).1 (CoalitionLocalGadget.corner (CoalitionLocalGadget.nextCorner (ι (e,1)).2))=
        w.1 (ι (e,1)).1 (CoalitionLocalGadget.corner (ι (e,1)).2))=_
    convert h using 1
    apply Bool.eq_iff_iff.mpr
    simp only [CountingWheelPartition.port,decide_eq_true_eq]
    constructor
    · intro he; exact decide_eq_true he.symm
    · intro he; exact (of_decide_eq_true he).symm

def chainPairs (c : ChainColors M α) : Fin M → (α×α)×(α×α) :=
  fun e=>((c e 0,c e 1),(c e 6,c e 7))

theorem strip_input (r : Nat) (hr : 0<r)
    (s : Fin (CountingColorMixerStripGraph.vertexCount (2*r-1)) → Fin 64) :
    inputPair (2*r-1) (pullColors (2*r-1) s)=
      (s ((CountingStripTerminals.stripEquiv r hr).symm (.inl 0)),
       s ((CountingStripTerminals.stripEquiv r hr).symm (.inl 1))) := by
  have ht (i : Fin 4) : (CountingStripTerminals.stripEquiv r hr).symm (.inl i)=terminalVertex r hr i := by
    rw [←terminal_split r hr i,Equiv.symm_apply_apply]
  simp only [inputPair,pullColors,input_left_vertex r hr,input_right_vertex r hr,ht]

theorem strip_output (r : Nat) (hr : 0<r)
    (s : Fin (CountingColorMixerStripGraph.vertexCount (2*r-1)) → Fin 64) :
    outputPair (2*r-1) (pullColors (2*r-1) s)=
      (s ((CountingStripTerminals.stripEquiv r hr).symm (.inl 2)),
       s ((CountingStripTerminals.stripEquiv r hr).symm (.inl 3))) := by
  have ht (i : Fin 4) : (CountingStripTerminals.stripEquiv r hr).symm (.inl i)=terminalVertex r hr i := by
    rw [←terminal_split r hr i,Equiv.symm_apply_apply]
  simp only [outputPair,pullColors,output_left_vertex r hr,output_right_vertex r hr,ht]

theorem chainPair_inside (c : ChainColors M (Fin 64)) (d : Fin M × Fin 2) :
    CountingProjectedNetwork.inside (chainPairs c) d=
      (c (chainPort d 0).1 (chainPort d 0).2,c (chainPort d 1).1 (chainPort d 1).2) := by
  rcases d with ⟨e,s⟩
  fin_cases s <;> rfl

theorem compatible_iff (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (w : CountingWheelPartition.Config N) (c : ChainColors M (Fin 64)) (s : StripColors M r (Fin 64)) :
    Compatible ι r hr (w.1,c,s) ↔
      ∀d,inputPair (2*r-1) (pullColors (2*r-1) (s d))=wheelBoundary ι w d ∧
        outputPair (2*r-1) (pullColors (2*r-1) (s d))=CountingProjectedNetwork.inside (chainPairs c) d := by
  simp only [strip_input r hr,strip_output r hr,chainPair_inside]
  constructor
  · intro h d
    exact ⟨Prod.ext (h d 0) (h d 1),Prod.ext (h d 2) (h d 3)⟩
  · intro h d t
    fin_cases t
    · exact congrArg Prod.fst (h d).1
    · exact congrArg Prod.snd (h d).1
    · exact congrArg Prod.fst (h d).2
    · exact congrArg Prod.snd (h d).2

theorem chainPairs_fiber {z : CountingProjectedNetwork.Interior M}
    (c : ∀e,CountingCoalitionChain.FullFiber (z e).1.1 (z e).1.2 (z e).2.1 (z e).2.2) :
    chainPairs (fun e=>(c e).1)=z := by
  funext e
  exact Prod.ext (Prod.ext (c e).2.1.1 (c e).2.1.2.1)
    (Prod.ext (c e).2.1.2.2.1 (c e).2.1.2.2.2)

def literalPieces (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r k : Nat)
    (x : CountingLiteralNetwork.Fiber (wheelBoundary ι) k (2*r-1)) : Pieces N M r (Fin 64) :=
  (x.1.1.1.1,fun e=>(x.2.1 e).1,fun d=>(x.2.2 d).1)

theorem literalPieces_compatible (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (k : Nat) (x : CountingLiteralNetwork.Fiber (wheelBoundary ι) k (2*r-1)) :
    Compatible ι r hr (literalPieces ι r k x) := by
  apply (compatible_iff ι r hr x.1.1.1 _ _).mpr
  rw [chainPairs_fiber]
  exact fun d=>⟨(x.2.2 d).2.1,(x.2.2 d).2.2.1⟩

end CountingGlobalColorFiber
