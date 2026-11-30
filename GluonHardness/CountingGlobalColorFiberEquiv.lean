import GluonHardness.CountingGlobalColorFiberPieces

/-! The actual global colorings satisfying all local maxima are in bijection
with the finite literal network fibers, including each shared boundary once. -/
noncomputable section
namespace CountingGlobalColorFiber
attribute [local instance] Classical.propDecidable
open CountingGlobalGraphCore CountingColorMixerStripCounting
set_option maxHeartbeats 1500000

def Maximal (r k : Nat) (p : Pieces N M r (Fin 64)) : Prop :=
  (∀v,CountingWheelLocal.score (p.1 v)=12) ∧
  (∀e,CoalitionLocalGadget.edgeScore (p.2.1 e)=16) ∧
  (∀d,ClassedWeightEvaluation.weightedScore (CountingColorMixerStripGraph.graph (2*r-1))
    (CountingColorMixerStripGraph.classes (2*r-1)) (CountingColorMixerGraph.weights 1) (p.2.2 d)=
      4*((2*r-1 : Nat)+1 : Int)) ∧
  CubicIndependentMultiplicity.selectedCount (fun v=>decide (p.1 v 0=p.1 v 1))=k

abbrev MaxPieces (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r) (k : Nat) :=
  {p : Pieces N M r (Fin 64) // Compatible ι r hr p ∧ Maximal r k p}

abbrev GlobalFiber (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r) (k : Nat) :=
  {z : Vertex N M r → Fin 64 // Maximal r k (restrict ι r hr z)}

def globalPiecesEquiv (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r) (k : Nat) :
    GlobalFiber ι r hr k ≃ MaxPieces ι r hr k where
  toFun z := ⟨restrict ι r hr z.1,restrict_compatible ι r hr z.1,z.2⟩
  invFun p := ⟨join r hr p.1,by rw [restrict_join ι r hr p.1 p.2.1]; exact p.2.2⟩
  left_inv z := Subtype.ext (join_restrict ι r hr z.1)
  right_inv p := Subtype.ext (restrict_join ι r hr p.1 p.2.1)

def toLiteral (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r) (k : Nat)
    (p : MaxPieces ι r hr k) : CountingLiteralNetwork.Fiber (wheelBoundary ι) k (2*r-1) :=
  ⟨⟨(⟨p.1.1,p.2.2.1⟩,chainPairs p.1.2.1),p.2.2.2.2.2⟩,
    (fun e=>⟨p.1.2.1 e,⟨rfl,rfl,rfl,rfl⟩,p.2.2.2.1 e⟩),
    (fun d=>⟨p.1.2.2 d,
      ((compatible_iff ι r hr ⟨p.1.1,p.2.2.1⟩ _ _).mp p.2.1 d).1,
      ((compatible_iff ι r hr ⟨p.1.1,p.2.2.1⟩ _ _).mp p.2.1 d).2,
      p.2.2.2.2.1 d⟩)⟩

def fromLiteral (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r) (k : Nat)
    (x : CountingLiteralNetwork.Fiber (wheelBoundary ι) k (2*r-1)) : MaxPieces ι r hr k :=
  ⟨literalPieces ι r k x,literalPieces_compatible ι r hr k x,
    x.1.1.1.2,(fun e=>(x.2.1 e).2.2),(fun d=>(x.2.2 d).2.2.2),x.1.2⟩

theorem literalPieces_injective (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r k : Nat) :
    Function.Injective (literalPieces ι r k) := by
  intro x y h
  rcases x with ⟨⟨⟨⟨wx,hwx⟩,zx⟩,hkx⟩,cx,sx⟩
  rcases y with ⟨⟨⟨⟨wy,hwy⟩,zy⟩,hky⟩,cy,sy⟩
  have hw : wx=wy := congrArg Prod.fst h
  subst wy
  have hc : (fun e=>(cx e).1)=(fun e=>(cy e).1) := congrArg (fun p=>p.2.1) h
  have hz : zx=zy := (chainPairs_fiber cx).symm.trans
    ((congrArg chainPairs hc).trans (chainPairs_fiber cy))
  subst zy
  have hcc : cx=cy := funext (fun e=>Subtype.ext (congrFun hc e))
  subst cy
  have hs : (fun d=>(sx d).1)=(fun d=>(sy d).1) := congrArg (fun p=>p.2.2) h
  have hss : sx=sy := funext (fun d=>Subtype.ext (congrFun hs d))
  subst sy
  rfl

def piecesLiteralEquiv (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r) (k : Nat) :
    MaxPieces ι r hr k ≃ CountingLiteralNetwork.Fiber (wheelBoundary ι) k (2*r-1) where
  toFun := toLiteral ι r hr k
  invFun := fromLiteral ι r hr k
  left_inv p := Subtype.ext rfl
  right_inv x := literalPieces_injective ι r k rfl

def globalLiteralEquiv (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r) (k : Nat) :
    GlobalFiber ι r hr k ≃ CountingLiteralNetwork.Fiber (wheelBoundary ι) k (2*r-1) :=
  (globalPiecesEquiv ι r hr k).trans (piecesLiteralEquiv ι r hr k)

theorem global_card_sample (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r) (k : Nat) :
    (Fintype.card (GlobalFiber ι r hr k) : Rat)=CountingNetworkSamples.sample (wheelBoundary ι) k r := by
  classical
  rw [Fintype.card_congr (globalLiteralEquiv ι r hr k)]
  exact CountingLiteralNetwork.fiber_card_sample _ _ _ hr

abbrev NumberedGlobalFiber (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r) (k : Nat) :=
  {z : Fin (vertexCount N M r) → Fin 64 //
    Maximal r k (restrict ι r hr (numberedColorsEquiv N M r (Fin 64) z))}

def numberedGlobalEquiv (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r) (k : Nat) :
    NumberedGlobalFiber ι r hr k ≃ GlobalFiber ι r hr k :=
  Equiv.subtypeEquiv (numberedColorsEquiv N M r (Fin 64)) (fun _=>Iff.rfl)

theorem numbered_card_sample (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r) (k : Nat) :
    (Fintype.card (NumberedGlobalFiber ι r hr k) : Rat)=CountingNetworkSamples.sample (wheelBoundary ι) k r := by
  rw [Fintype.card_congr (numberedGlobalEquiv ι r hr k)]
  exact global_card_sample ι r hr k

end CountingGlobalColorFiber
