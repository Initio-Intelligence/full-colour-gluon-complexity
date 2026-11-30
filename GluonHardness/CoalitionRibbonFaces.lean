import GluonHardness.CoalitionRibbonSplice

/-! Boundary transition identities for the actual global splice. -/
namespace CoalitionRibbonSplice
open Color.MedialNetwork

def pairFlip (m : Nat) : Equiv.Perm (Fin (m*2)) :=
  ((finProdFinEquiv : Dart m ≃ Fin (m*2)).symm.trans (edgeSwitch (fun _ => true))).trans finProdFinEquiv

def edgeFlip (N M : Nat) : Equiv.Perm (ExpandedDart N M) :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (pairFlip 13))
    (Equiv.prodCongr (Equiv.refl _) (pairFlip 37))

def boundary {N M : Nat} (ι : Incidence N M) : Equiv.Perm (ExpandedDart N M) :=
  (edgeFlip N M).trans (rotation ι).symm

def baseBoundary (N M : Nat) : Equiv.Perm (ExpandedDart N M) :=
  (edgeFlip N M).trans (baseRotation N M).symm

def sourceBoundary {N M : Nat} (ι : Incidence N M) : Equiv.Perm (Dart M) :=
  (edgeSwitch (fun _ => true)).trans (sourceRotation ι).symm

theorem boundary_apply {N M : Nat} (ι : Incidence N M) (d : ExpandedDart N M) :
    boundary ι d=unsplice ι (baseBoundary N M d) := rfl

def middleCode : Fin 3 → Fin 26 := ![13,17,21]
def midOneCode : Fin 2 → Fin 74 := ![46,45]
def midTwoCode : Fin 2 → Fin 74 := ![68,19]
def gapMiddle {N M : Nat} (p : Fin N × Fin 3) : ExpandedDart N M := .inl (p.1,middleCode p.2)
def midOne {N M : Nat} (d : Dart M) : ExpandedDart N M := .inr (d.1,midOneCode d.2)
def midTwo {N M : Nat} (d : Dart M) : ExpandedDart N M := .inr (d.1,midTwoCode d.2)

@[simp] theorem wheelRole_middle : ∀ p,wheelRole (middleCode p)=none := by decide +kernel
@[simp] theorem chainRole_midOne : ∀ s,chainRole (midOneCode s)=none := by decide +kernel
@[simp] theorem chainRole_midTwo : ∀ s,chainRole (midTwoCode s)=none := by decide +kernel
@[simp] theorem unsplice_gapMiddle {N M : Nat} (ι : Incidence N M) (p : Fin N × Fin 3) :
    unsplice ι (gapMiddle p)=gapMiddle p := by simp [gapMiddle,unsplice]
@[simp] theorem unsplice_midOne {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    unsplice ι (midOne d)=midOne d := by simp [midOne,unsplice]
@[simp] theorem unsplice_midTwo {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    unsplice ι (midTwo d)=midTwo d := by simp [midTwo,unsplice]

theorem baseBoundary_front {N M : Nat} (d : Dart M) : baseBoundary N M (front d)=back d := by
  have h : ∀ s,CoalitionRibbonTiles.Chain.nextTable (pairFlip 37 (frontCode s))=backCode s := by decide +kernel
  change Sum.inr (d.1,CoalitionRibbonTiles.Chain.nextTable (pairFlip 37 (frontCode d.2)))=_
  rw [h]
  rfl

theorem baseBoundary_back {N M : Nat} (d : Dart M) : baseBoundary N M (back d)=midOne d := by
  have h : ∀ s,CoalitionRibbonTiles.Chain.nextTable (pairFlip 37 (backCode s))=midOneCode s := by decide +kernel
  change Sum.inr (d.1,CoalitionRibbonTiles.Chain.nextTable (pairFlip 37 (backCode d.2)))=_
  rw [h]
  rfl

theorem baseBoundary_midOne {N M : Nat} (d : Dart M) : baseBoundary N M (midOne d)=midTwo d := by
  have h : ∀ s,CoalitionRibbonTiles.Chain.nextTable (pairFlip 37 (midOneCode s))=midTwoCode s := by decide +kernel
  change Sum.inr (d.1,CoalitionRibbonTiles.Chain.nextTable (pairFlip 37 (midOneCode d.2)))=_
  rw [h]
  rfl

theorem baseBoundary_midTwo {N M : Nat} (d : Dart M) :
    baseBoundary N M (midTwo d)=front (edgeSwitch (fun _ => true) d) := by
  have h : ∀ s,CoalitionRibbonTiles.Chain.nextTable (pairFlip 37 (midTwoCode s))=
      frontCode ((Equiv.swap 0 1) s) := by decide +kernel
  change Sum.inr (d.1,CoalitionRibbonTiles.Chain.nextTable (pairFlip 37 (midTwoCode d.2)))=_
  rw [h]
  rfl

theorem baseBoundary_wheel {N M : Nat} (p : Fin N × Fin 3) :
    baseBoundary N M (wheelCut (shift N p))=gapMiddle p := by
  have h : ∀ p,CoalitionRibbonTiles.Wheel.prevTable (pairFlip 13 (wheelCode (portNext p)))=
      middleCode p := by decide +kernel
  change Sum.inl (p.1,CoalitionRibbonTiles.Wheel.prevTable (pairFlip 13 (wheelCode (portNext p.2))))=_
  rw [h]
  rfl

theorem baseBoundary_gapMiddle {N M : Nat} (p : Fin N × Fin 3) :
    baseBoundary N M (gapMiddle p)=wheelCut p := by
  have h : ∀ p,CoalitionRibbonTiles.Wheel.prevTable (pairFlip 13 (middleCode p))=
      wheelCode p := by decide +kernel
  change Sum.inl (p.1,CoalitionRibbonTiles.Wheel.prevTable (pairFlip 13 (middleCode p.2)))=_
  rw [h]
  rfl

@[simp] theorem boundary_front {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    boundary ι (front d)=wheelCut (shift N (ι d)) := by
  rw [boundary_apply,baseBoundary_front,unsplice_back]
@[simp] theorem boundary_wheel {N M : Nat} (ι : Incidence N M) (p : Fin N × Fin 3) :
    boundary ι (wheelCut (shift N p))=gapMiddle p := by
  rw [boundary_apply,baseBoundary_wheel,unsplice_gapMiddle]
@[simp] theorem boundary_gapMiddle {N M : Nat} (ι : Incidence N M) (p : Fin N × Fin 3) :
    boundary ι (gapMiddle p)=front (ι.symm p) := by
  rw [boundary_apply,baseBoundary_gapMiddle,unsplice_wheel]
@[simp] theorem boundary_back {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    boundary ι (back d)=midOne d := by
  rw [boundary_apply,baseBoundary_back,unsplice_midOne]
@[simp] theorem boundary_midOne {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    boundary ι (midOne d)=midTwo d := by
  rw [boundary_apply,baseBoundary_midOne,unsplice_midTwo]
@[simp] theorem boundary_midTwo {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    boundary ι (midTwo d)=back (sourceBoundary ι d) := by
  rw [boundary_apply,baseBoundary_midTwo,unsplice_front]
  rfl

theorem boundary_gap_three {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    ((boundary ι)^3) (front d)=front d := by
  simp [pow_succ,Equiv.Perm.mul_apply]

theorem boundary_source_three {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    ((boundary ι)^3) (back d)=back (sourceBoundary ι d) := by
  simp [pow_succ,Equiv.Perm.mul_apply]

theorem boundary_source_iterate {N M : Nat} (ι : Incidence N M) (k : Nat) (d : Dart M) :
    ((boundary ι)^(3*k)) (back d)=back (((sourceBoundary ι)^k) d) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,pow_add,Equiv.Perm.mul_apply,boundary_source_three]
    rw [pow_succ,Equiv.Perm.mul_apply]
    exact ih (sourceBoundary ι d)

#print axioms boundary_gap_three
#print axioms boundary_source_three
#print axioms boundary_source_iterate
end CoalitionRibbonSplice
