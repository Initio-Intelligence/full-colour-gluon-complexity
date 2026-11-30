import GluonHardness.EncodedQueryFamily
import GluonHardness.EncodedQueryRecovery

namespace Color.EncodedQueryFamilySemantics
open EncodedQueryFamily EncodedParentCoordinates EncodedParentHierarchy
open EncodedLegalNodes EncodedNodeRecovery EncodedQueryRecovery

theorem grid_eq (pz pw : ∀ k, Fin 4 ⊕ Fin k) (n k p : Nat) :
    grid (((parentList pz n,parentList pw n),n),(k,p))=
      List.ofFn (fun i : Fin (outerCount n) =>
        List.ofFn (fun a : Fin (innerCount n) => query pz pw n k p i a)) := by
  apply List.ext_getElem
  · simp [grid,outerNodes_length,EncodedParentCoordinates.outerCount]
  · intro i hi hi'
    have hiN : i<outerCount n := by simpa using hi'
    simp only [grid,List.getElem_map,List.getElem_ofFn]
    change row (((parentList pz n,parentList pw n),n),(k,p)) (outer pz pw n ⟨i,hiN⟩)=_
    apply List.ext_getElem
    · simp [EncodedParentCoordinates.innerCount,row,innerNodes_length pz pw n _ (by rw [Int.cast_natCast]; exact (outer_spec pz pw n ⟨i,hiN⟩).2)]
    · intro a ha ha'
      simp only [row,List.getElem_map,List.getElem_ofFn]
      rfl


theorem compile_eq (g mix k p : Nat) (w : List (Fin (4+g) × Fin (4+g))) :
    compile (((g,mix),EncodedSeedScheduleCorrect.encodeWord w),(k,p))=
      List.ofFn (fun i : Fin (outerCount (SeedSelectedSchedule.scheduleLength g mix w)) =>
        List.ofFn (fun a : Fin (innerCount (SeedSelectedSchedule.scheduleLength g mix w)) =>
          query (SeedSelectedSchedule.scheduleParent g mix w false)
            (SeedSelectedSchedule.scheduleParent g mix w true)
            (SeedSelectedSchedule.scheduleLength g mix w) k p i a)) := by
  unfold compile prepare
  rw [EncodedSeedScheduleCorrect.parentZ_correct,EncodedSeedScheduleCorrect.parentW_correct]
  simpa only [EncodedSeedScheduleCorrect.encodeWord,List.length_map,
    SeedSelectedSchedule.scheduleLength] using
    grid_eq (SeedSelectedSchedule.scheduleParent g mix w false)
      (SeedSelectedSchedule.scheduleParent g mix w true)
      (SeedSelectedSchedule.scheduleLength g mix w) k p

#print axioms compile_eq

#print axioms grid_eq
end Color.EncodedQueryFamilySemantics
