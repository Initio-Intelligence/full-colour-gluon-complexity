import GluonHardness.CoalitionRibbonTiles
import GluonHardness.CoalitionOrientedGraphCompiler

/-! Explicit global corner splicing from a cubic incidence equivalence.
This module constructs the permutation; Euler preservation is a later theorem. -/
namespace CoalitionRibbonSplice
open Color.MedialNetwork

abbrev ExpandedDart (N M : Nat) := (Fin N × Fin 26) ⊕ (Fin M × Fin 74)
abbrev Incidence (N M : Nat) := Dart M ≃ (Fin N × Fin 3)

def portNext : Equiv.Perm (Fin 3) where
  toFun := ![1,2,0]
  invFun := ![2,0,1]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def shift (N : Nat) : Equiv.Perm (Fin N × Fin 3) := Equiv.prodCongr (Equiv.refl _) portNext

def sourceRotation {N M : Nat} (ι : Incidence N M) : Equiv.Perm (Dart M) :=
  (ι.trans (shift N)).trans ι.symm

def wheelCode : Fin 3 → Fin 26 := ![23,15,19]
def frontCode : Fin 2 → Fin 74 := ![22,59]
def backCode : Fin 2 → Fin 74 := ![20,67]
def wheelRole (i : Fin 26) : Option (Fin 3) :=
  if i=23 then some 0 else if i=15 then some 1 else if i=19 then some 2 else none
def chainRole (i : Fin 74) : Option (Fin 2 × Bool) :=
  if i=22 then some (0,false) else if i=59 then some (1,false) else
  if i=20 then some (0,true) else if i=67 then some (1,true) else none

@[simp] theorem wheelRole_code : ∀ p,wheelRole (wheelCode p)=some p := by decide +kernel
@[simp] theorem chainRole_front : ∀ s,chainRole (frontCode s)=some (s,false) := by decide +kernel
@[simp] theorem chainRole_back : ∀ s,chainRole (backCode s)=some (s,true) := by decide +kernel

theorem wheelRole_spec : ∀ i p,wheelRole i=some p → i=wheelCode p := by decide +kernel
theorem chainRole_spec : ∀ i s b,chainRole i=some (s,b) →
    i=if b then backCode s else frontCode s := by decide +kernel

def wheelCut {N M : Nat} (p : Fin N × Fin 3) : ExpandedDart N M := .inl (p.1,wheelCode p.2)
def front {N M : Nat} (d : Dart M) : ExpandedDart N M := .inr (d.1,frontCode d.2)
def back {N M : Nat} (d : Dart M) : ExpandedDart N M := .inr (d.1,backCode d.2)

def splice {N M : Nat} (ι : Incidence N M) : ExpandedDart N M → ExpandedDart N M
  | .inl (v,i) => match wheelRole i with
    | none => .inl (v,i)
    | some p => back (ι.symm ((shift N).symm (v,p)))
  | .inr (e,i) => match chainRole i with
    | none => .inr (e,i)
    | some (s,false) => wheelCut (ι (e,s))
    | some (s,true) => front (sourceRotation ι (e,s))

def unsplice {N M : Nat} (ι : Incidence N M) : ExpandedDart N M → ExpandedDart N M
  | .inl (v,i) => match wheelRole i with
    | none => .inl (v,i)
    | some p => front (ι.symm (v,p))
  | .inr (e,i) => match chainRole i with
    | none => .inr (e,i)
    | some (s,false) => back ((sourceRotation ι).symm (e,s))
    | some (s,true) => wheelCut (shift N (ι (e,s)))

@[simp] theorem splice_wheel {N M : Nat} (ι : Incidence N M) (p : Fin N × Fin 3) :
    splice ι (wheelCut p)=back (ι.symm ((shift N).symm p)) := by simp [wheelCut,splice]
@[simp] theorem splice_front {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    splice ι (front d)=wheelCut (ι d) := by simp [front,splice]
@[simp] theorem splice_back {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    splice ι (back d)=front (sourceRotation ι d) := by simp [back,splice]
@[simp] theorem unsplice_wheel {N M : Nat} (ι : Incidence N M) (p : Fin N × Fin 3) :
    unsplice ι (wheelCut p)=front (ι.symm p) := by simp [wheelCut,unsplice]
@[simp] theorem unsplice_front {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    unsplice ι (front d)=back ((sourceRotation ι).symm d) := by simp [front,unsplice]
@[simp] theorem unsplice_back {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    unsplice ι (back d)=wheelCut (shift N (ι d)) := by simp [back,unsplice]

theorem splice_inverse {N M : Nat} (ι : Incidence N M) (d : ExpandedDart N M) :
    unsplice ι (splice ι d)=d ∧ splice ι (unsplice ι d)=d := by
  rcases d with ⟨v,i⟩ | ⟨e,i⟩
  · cases h : wheelRole i with
    | none => simp [splice,unsplice,h]
    | some p =>
      obtain rfl := wheelRole_spec i p h
      change unsplice ι (splice ι (wheelCut (v,p)))=wheelCut (v,p) ∧
        splice ι (unsplice ι (wheelCut (v,p)))=wheelCut (v,p)
      simp
  · cases h : chainRole i with
    | none => simp [splice,unsplice,h]
    | some p =>
      rcases p with ⟨s,b⟩
      have hh := chainRole_spec i s b h
      cases b
      · simp only [Bool.false_eq_true,ite_false] at hh
        subst i
        change unsplice ι (splice ι (front (e,s)))=front (e,s) ∧
          splice ι (unsplice ι (front (e,s)))=front (e,s)
        simp [sourceRotation]
      · simp only [ite_true] at hh
        subst i
        change unsplice ι (splice ι (back (e,s)))=back (e,s) ∧
          splice ι (unsplice ι (back (e,s)))=back (e,s)
        simp [sourceRotation]

def splicePermutation {N M : Nat} (ι : Incidence N M) : Equiv.Perm (ExpandedDart N M) where
  toFun := splice ι
  invFun := unsplice ι
  left_inv d := (splice_inverse ι d).1
  right_inv d := (splice_inverse ι d).2

def wheelPermutation : Equiv.Perm (Fin 26) where
  toFun := CoalitionRibbonTiles.Wheel.nextTable
  invFun := CoalitionRibbonTiles.Wheel.prevTable
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def reversedChainPermutation : Equiv.Perm (Fin 74) where
  toFun := CoalitionRibbonTiles.Chain.prevTable
  invFun := CoalitionRibbonTiles.Chain.nextTable
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def baseRotation (N M : Nat) : Equiv.Perm (ExpandedDart N M) :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) wheelPermutation)
    (Equiv.prodCongr (Equiv.refl _) reversedChainPermutation)

def rotation {N M : Nat} (ι : Incidence N M) : Equiv.Perm (ExpandedDart N M) :=
  (splicePermutation ι).trans (baseRotation N M)

def left {N M : Nat} (ι : Incidence N M) (j : Fin M) : Fin N := (ι (j,0)).1
def right {N M : Nat} (ι : Incidence N M) (j : Fin M) : Fin N := (ι (j,1)).1
def leftPort {N M : Nat} (ι : Incidence N M) (j : Fin M) : Fin 3 := (ι (j,0)).2
def rightPort {N M : Nat} (ι : Incidence N M) (j : Fin M) : Fin 3 := (ι (j,1)).2

def vertexOf {N M : Nat} (ι : Incidence N M) : ExpandedDart N M → CoalitionGraphCompiler.Vertex N M
  | .inl (v,i) => .inl (v,CoalitionRibbonTiles.Wheel.vertexLabel (finProdFinEquiv.symm i))
  | .inr (e,i) => CoalitionOrientedGraphCompiler.edgeNode (left ι) (right ι) (leftPort ι) (rightPort ι) e
      (CoalitionRibbonTiles.Chain.vertexLabel (finProdFinEquiv.symm i))

@[simp] theorem vertexOf_wheelCut {N M : Nat} (ι : Incidence N M) (p : Fin N × Fin 3) :
    vertexOf ι (wheelCut p)=Sum.inl (p.1,CoalitionLocalGadget.corner p.2) := by
  have h : ∀ p,CoalitionRibbonTiles.Wheel.vertexLabel (finProdFinEquiv.symm (wheelCode p))=
      CoalitionLocalGadget.corner p := by decide +kernel
  change Sum.inl (p.1,CoalitionRibbonTiles.Wheel.vertexLabel (finProdFinEquiv.symm (wheelCode p.2)))=_
  rw [h]

@[simp] theorem vertexOf_front {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    vertexOf ι (front d)=Sum.inl ((ι d).1,CoalitionLocalGadget.corner (ι d).2) := by
  have h : ∀ s,CoalitionRibbonTiles.Chain.vertexLabel (finProdFinEquiv.symm (frontCode s))=
      if s=0 then 0 else 7 := by decide +kernel
  change CoalitionOrientedGraphCompiler.edgeNode (left ι) (right ι) (leftPort ι) (rightPort ι) d.1
    (CoalitionRibbonTiles.Chain.vertexLabel (finProdFinEquiv.symm (frontCode d.2)))=_
  rw [h]
  rcases d with ⟨e,s⟩
  fin_cases s <;> rfl

@[simp] theorem vertexOf_back {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    vertexOf ι (back d)=Sum.inl ((ι d).1,CoalitionLocalGadget.corner (portNext (ι d).2)) := by
  have h : ∀ s,CoalitionRibbonTiles.Chain.vertexLabel (finProdFinEquiv.symm (backCode s))=
      if s=0 then 1 else 6 := by decide +kernel
  have hn : ∀ p,CoalitionLocalGadget.nextCorner p=portNext p := by decide +kernel
  change CoalitionOrientedGraphCompiler.edgeNode (left ι) (right ι) (leftPort ι) (rightPort ι) d.1
    (CoalitionRibbonTiles.Chain.vertexLabel (finProdFinEquiv.symm (backCode d.2)))=_
  rw [h]
  rcases d with ⟨e,s⟩
  fin_cases s
  all_goals
    change Sum.inl (_,CoalitionLocalGadget.corner (CoalitionLocalGadget.nextCorner _))=Sum.inl (_,CoalitionLocalGadget.corner (portNext _))
    rw [hn]
    rfl

theorem vertexOf_splice {N M : Nat} (ι : Incidence N M) (d : ExpandedDart N M) :
    vertexOf ι (splice ι d)=vertexOf ι d := by
  rcases d with ⟨v,i⟩ | ⟨e,i⟩
  · cases h : wheelRole i with
    | none => simp [splice,h]
    | some p =>
      obtain rfl := wheelRole_spec i p h
      change vertexOf ι (splice ι (wheelCut (v,p)))=vertexOf ι (wheelCut (v,p))
      simp [shift]
  · cases h : chainRole i with
    | none => simp [splice,h]
    | some p =>
      rcases p with ⟨s,b⟩
      have hh := chainRole_spec i s b h
      cases b
      · simp only [Bool.false_eq_true,ite_false] at hh
        subst i
        change vertexOf ι (splice ι (front (e,s)))=vertexOf ι (front (e,s))
        simp
      · simp only [ite_true] at hh
        subst i
        change vertexOf ι (splice ι (back (e,s)))=vertexOf ι (back (e,s))
        simp [sourceRotation,shift]

theorem vertexOf_base {N M : Nat} (ι : Incidence N M) (d : ExpandedDart N M) :
    vertexOf ι (baseRotation N M d)=vertexOf ι d := by
  rcases d with ⟨v,i⟩ | ⟨e,i⟩
  · have h : ∀ i : Fin 26,CoalitionRibbonTiles.Wheel.vertexLabel
        (finProdFinEquiv.symm (CoalitionRibbonTiles.Wheel.nextTable i))=
        CoalitionRibbonTiles.Wheel.vertexLabel (finProdFinEquiv.symm i) := by decide +kernel
    exact congrArg (fun x => Sum.inl (v,x)) (h i)
  · have h : ∀ i : Fin 74,CoalitionRibbonTiles.Chain.vertexLabel
        (finProdFinEquiv.symm (CoalitionRibbonTiles.Chain.prevTable i))=
        CoalitionRibbonTiles.Chain.vertexLabel (finProdFinEquiv.symm i) := by decide +kernel
    exact congrArg (CoalitionOrientedGraphCompiler.edgeNode (left ι) (right ι) (leftPort ι) (rightPort ι) e) (h i)

theorem rotation_incidence {N M : Nat} (ι : Incidence N M) (d : ExpandedDart N M) :
    vertexOf ι (rotation ι d)=vertexOf ι d :=
  (vertexOf_base ι (splice ι d)).trans (vertexOf_splice ι d)

#print axioms rotation_incidence

#print axioms splice_inverse
#print axioms rotation
end CoalitionRibbonSplice
