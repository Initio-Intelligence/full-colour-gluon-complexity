import GluonHardness.CountingStripTerminals
import GluonHardness.CountingWheelGraph
import GluonHardness.CoalitionRibbonTiles
import GluonHardness.EncodedCoalition

/-! Literal global counting graph: corrected wheels, original edge chains, and
one even-power NOT strip at each incidence. This file defines exact endpoint
identifications only; the global planar ribbon is a separate obligation. -/
namespace CountingGlobalGraphCore
open Color.MedialNetwork SubdivisionInterpolation
set_option backward.isDefEq.respectTransparency false

abbrev Vertex (N M r : Nat) := (Fin N × Fin 7) ⊕ ((Fin M × Fin 14) ⊕ ((Fin M × Fin 2) × Fin (12*r-2)))
abbrev Edge (N M r : Nat) := (Fin N × Fin 55) ⊕ ((Fin M × Fin 37) ⊕
  ((Fin M × Fin 2) × Fin (CountingColorMixerStripGraph.edgeCount (2*r-1))))

def portSide (d : Fin M × Fin 2) (s : Fin 2) : Fin 2 :=
  if d.2=0 then s else Equiv.swap 0 1 s

def wheelPort (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (d : Fin M × Fin 2) (s : Fin 2) : Fin N × Fin 7 :=
  ((ι d).1,if portSide d s=0 then CoalitionLocalGadget.corner (ι d).2
    else CoalitionLocalGadget.corner (CoalitionLocalGadget.nextCorner (ι d).2))

def chainPort (d : Fin M × Fin 2) (s : Fin 2) : Fin M × Fin 14 :=
  (d.1,(![![0,1],![6,7]] d.2) s)

def terminalLabel (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat)
    (d : Fin M × Fin 2) : Fin 4 → Vertex N M r :=
  ![.inl (wheelPort ι d 0),.inl (wheelPort ι d 1),.inr (.inl (chainPort d 0)),.inr (.inl (chainPort d 1))]

def stripLabel (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (d : Fin M × Fin 2) (v : Fin (CountingColorMixerStripGraph.vertexCount (2*r-1))) : Vertex N M r :=
  Sum.elim (terminalLabel ι r d) (fun i=>.inr (.inr (d,i))) (CountingStripTerminals.stripEquiv r hr v)

def chainClass (i : Fin 37) : Fin 7 :=
  ⟨(EncodedCoalition.chain.getD i.val ((0,0),0)).2,
    (show ∀i : Fin 37,(EncodedCoalition.chain.getD i.val ((0,0),0)).2<7 by decide +kernel) i⟩

def left (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r) : Edge N M r → Vertex N M r
  | .inl (v,i) => .inl (v,CountingWheelGraph.graph.left i)
  | .inr (.inl (e,i)) => .inr (.inl (e,(CoalitionRibbonTiles.Chain.endpoints i).1))
  | .inr (.inr (d,i)) => stripLabel ι r hr d ((CountingColorMixerStripGraph.graph (2*r-1)).left i)

def right (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r) : Edge N M r → Vertex N M r
  | .inl (v,i) => .inl (v,CountingWheelGraph.graph.right i)
  | .inr (.inl (e,i)) => .inr (.inl (e,(CoalitionRibbonTiles.Chain.endpoints i).2))
  | .inr (.inr (d,i)) => stripLabel ι r hr d ((CountingColorMixerStripGraph.graph (2*r-1)).right i)

def edgeClass (r : Nat) : Edge N M r → Fin 7
  | .inl (_,i) => CountingWheelGraph.classes i
  | .inr (.inl (_,i)) => chainClass i
  | .inr (.inr (_,i)) => CountingColorMixerStripGraph.classes (2*r-1) i

def vertexCount (N M r : Nat) : Nat := N*7+(M*14+(M*2)*(12*r-2))
def edgeCount (N M r : Nat) : Nat := N*55+(M*37+(M*2)*CountingColorMixerStripGraph.edgeCount (2*r-1))

def vertexEnumeration (N M r : Nat) : Vertex N M r ≃ Fin (vertexCount N M r) :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumCongr finProdFinEquiv
      ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv

def edgeEnumeration (N M r : Nat) : Edge N M r ≃ Fin (edgeCount N M r) :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumCongr finProdFinEquiv
      ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv

def graph (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r) :
    EdgeList (vertexCount N M r) (edgeCount N M r) where
  left i := vertexEnumeration N M r (left ι r hr ((edgeEnumeration N M r).symm i))
  right i := vertexEnumeration N M r (right ι r hr ((edgeEnumeration N M r).symm i))

def classes (r : Nat) (i : Fin (edgeCount N M r)) : Fin 7 :=
  edgeClass r ((edgeEnumeration N M r).symm i)

#print axioms stripLabel
#print axioms graph
end CountingGlobalGraphCore
