import GluonHardness.SubdivisionDarts

/-! The literal subdivision rotation: original vertex cycles, and one
transposition at each inserted degree-two vertex. -/
noncomputable section
namespace VariableSubdivision
open Color.MedialNetwork

abbrev OldVertex {e : Nat} (σ : Equiv.Perm (Dart e)) := Quotient (Equiv.Perm.SameCycle.setoid σ)
instance {e : Nat} (σ : Equiv.Perm (Dart e)) : Fintype (OldVertex σ) := Fintype.ofFinite _

def internalFlip {e : Nat} (extra : Fin e → Nat) : Equiv.Perm (InternalDart extra) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.swap 0 1)
def rawRotation {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) : Equiv.Perm (RawDart extra) :=
  ((dartDecomposition extra).trans (Equiv.sumCongr σ (internalFlip extra))).trans (dartDecomposition extra).symm
def rawFlip {e : Nat} (extra : Fin e → Nat) : Equiv.Perm (RawDart extra) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.swap 0 1)
def rawBoundary {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) : Equiv.Perm (RawDart extra) :=
  (rawFlip extra).trans (rawRotation σ extra).symm

def oldDart {e : Nat} (extra : Fin e → Nat) (d : Dart e) : RawDart extra :=
  (dartDecomposition extra).symm (.inl d)
def newDart {e : Nat} (extra : Fin e → Nat) (d : InternalDart extra) : RawDart extra :=
  (dartDecomposition extra).symm (.inr d)
def segment {e : Nat} (extra : Fin e → Nat) (i : Fin e) (j : Fin (extra i+1)) (s : Fin 2) : RawDart extra :=
  (⟨i,j⟩,s)

@[simp] theorem oldDart_zero {e : Nat} (extra : Fin e → Nat) (i : Fin e) :
    oldDart extra (i,0)=segment extra i 0 0 := rfl
@[simp] theorem oldDart_one {e : Nat} (extra : Fin e → Nat) (i : Fin e) :
    oldDart extra (i,1)=segment extra i (Fin.last (extra i)) 1 := rfl
@[simp] theorem newDart_zero {e : Nat} (extra : Fin e → Nat) (i : Fin e) (j : Fin (extra i)) :
    newDart extra (⟨i,j⟩,0)=segment extra i j.succ 0 := rfl
@[simp] theorem newDart_one {e : Nat} (extra : Fin e → Nat) (i : Fin e) (j : Fin (extra i)) :
    newDart extra (⟨i,j⟩,1)=segment extra i j.castSucc 1 := rfl

theorem rotation_old {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) (d : Dart e) :
    rawRotation σ extra (oldDart extra d)=oldDart extra (σ d) := by
  simp [rawRotation,oldDart]
theorem rotation_old_inverse {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) (d : Dart e) :
    (rawRotation σ extra).symm (oldDart extra d)=oldDart extra (σ.symm d) := by
  simp [rawRotation,oldDart]
theorem rotation_new {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) (d : InternalDart extra) :
    rawRotation σ extra (newDart extra d)=newDart extra (internalFlip extra d) := by
  simp [rawRotation,newDart]
theorem rotation_new_inverse {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) (d : InternalDart extra) :
    (rawRotation σ extra).symm (newDart extra d)=newDart extra (internalFlip extra d) := by
  simp [rawRotation,newDart,internalFlip]

theorem boundary_zero_internal {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat)
    (i : Fin e) (j : Fin (extra i)) :
    rawBoundary σ extra (segment extra i j.castSucc 0)=segment extra i j.succ 0 := by
  change (rawRotation σ extra).symm (newDart extra (⟨i,j⟩,1))=_
  rw [rotation_new_inverse]
  rfl

theorem boundary_zero_last {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) (i : Fin e) :
    rawBoundary σ extra (segment extra i (Fin.last (extra i)) 0)=oldDart extra (σ.symm (i,1)) := by
  change (rawRotation σ extra).symm (oldDart extra (i,1))=_
  exact rotation_old_inverse σ extra _

theorem boundary_one_internal {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat)
    (i : Fin e) (j : Fin (extra i)) :
    rawBoundary σ extra (segment extra i j.succ 1)=segment extra i j.castSucc 1 := by
  change (rawRotation σ extra).symm (newDart extra (⟨i,j⟩,0))=_
  rw [rotation_new_inverse]
  rfl

theorem boundary_one_zero {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) (i : Fin e) :
    rawBoundary σ extra (segment extra i 0 1)=oldDart extra (σ.symm (i,0)) := by
  change (rawRotation σ extra).symm (oldDart extra (i,0))=_
  exact rotation_old_inverse σ extra _

#print axioms rotation_old
#print axioms boundary_zero_internal
#print axioms boundary_one_zero
end VariableSubdivision
