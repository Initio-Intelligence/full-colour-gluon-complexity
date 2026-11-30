import GluonHardness.EncodedParentCoordinates
import GluonHardness.SharedPhysicalQuery

/-! Explicit integer direction numerators and recoil queries for finite parent arrays. -/
namespace EncodedPhysicalQuery
open SharedPhysicalQuery EncodedParentCoordinates

/-- Four times the stereographic null direction at `(a+ib)/2`. -/
def directionNumerator (v : Int × Int) : Vec4 :=
  (4+v.1*v.1+v.2*v.2,4*v.1,4*v.2,4-v.1*v.1-v.2*v.2)

def directionList (parentsZ parentsW : List Nat) (m : Nat) (j s : Int) : List Vec4 :=
  (List.range m).map (fun i => directionNumerator (sliceCoordinate parentsZ parentsW (4+i) j s))

abbrev Input := ((List Nat × List Nat) × (Nat × (Int × Int))) × (Nat × Nat)

def compile (input : Input) : Query :=
  SharedPhysicalQuery.compile ((input.2.1,
    directionList input.1.1.1 input.1.1.2 input.1.2.1 input.1.2.2.1 input.1.2.2.2),input.2.2)

theorem directionList_ofFn (parentsZ parentsW : List Nat) (m : Nat) (j s : Int) :
    directionList parentsZ parentsW m j s=
      List.ofFn (fun i : Fin m => directionNumerator (sliceCoordinate parentsZ parentsW (4+i.val) j s)) := by
  apply List.ext_getElem
  · simp [directionList]
  · intro i hi hi'
    simp [directionList]

theorem compile_length (input : Input) : (compile input).1.2.length=4+input.1.2.1 := by
  simp [compile,SharedPhysicalQuery.compile_length,directionList]

theorem compile_precision (input : Input) : (compile input).2=input.2.2 := rfl

#print axioms compile
#print axioms directionList_ofFn
end EncodedPhysicalQuery
