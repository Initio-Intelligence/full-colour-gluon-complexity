import GluonHardness.ActualWordRecovery
import GluonHardness.ActualColoringPostprocessing
import GluonHardness.EncodedPrimalQueries

/-! Literal whole-query-family reply postprocessing. The supplied vertex count is
explicit source metadata; correctness identifies it with the actual cycle count. -/
namespace SourceCountingReduction.ActualPrimalRecovery
open RationalInterpolationRuntime
abbrev Replies := List (List (List Fraction))
abbrev Input := (EncodedPrimalQueries.Input × Nat) × Replies

def wordValues (x : Input) : List Fraction :=
  ((List.range (EncodedPrimalQueries.queryCount x.1.1.1)).zip x.2).map (fun ir =>
    ActualWordRecovery.recover (EncodedPrimalQueries.parameters x.1.1 ir.1,ir.2))

def recover (x : Input) : Int :=
  ActualColoringPostprocessing.recover x.1.1.1 x.1.2 (wordValues x)

theorem wordValues_ofFn (x : EncodedPrimalQueries.Input) (v : Nat)
    (answers : Fin (EncodedPrimalQueries.queryCount x.1) → List (List Fraction)) :
    wordValues ((x,v),List.ofFn answers)=List.ofFn (fun i =>
      ActualWordRecovery.recover (EncodedPrimalQueries.parameters x i.val,answers i)) := by
  unfold wordValues
  have he : (List.range (EncodedPrimalQueries.queryCount x.1)).zip (List.ofFn answers)=
      List.ofFn (fun i => (i.val,answers i)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  dsimp only
  rw [he,List.map_ofFn]
  rfl

theorem wordValues_of_length (x : EncodedPrimalQueries.Input) (v n : Nat)
    (hlen : EncodedPrimalQueries.queryCount x.1=n) (answers : Fin n → List (List Fraction)) :
    wordValues ((x,v),List.ofFn answers)=List.ofFn (fun i =>
      ActualWordRecovery.recover (EncodedPrimalQueries.parameters x i.val,answers i)) := by
  subst n
  exact wordValues_ofFn x v answers

#print axioms wordValues_ofFn
#print axioms wordValues_of_length
end SourceCountingReduction.ActualPrimalRecovery
