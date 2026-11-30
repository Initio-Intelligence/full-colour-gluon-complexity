import GluonHardness.IndependentSetRegularizer

/-! Exact extension multiplicity of the unchanged five-vertex regularizer. -/
namespace SourceCountingReduction.ISRegularizerCountingLocal
open IndependentSetRegularizer Finset

def maximumExtensions (host : Bool) : Nat :=
  (univ.filter (fun s : Fin 5 → Bool=>independent s ∧ size s=2 ∧
    ¬(host=true ∧ s 0=true))).card

theorem maximumExtensions_eq (host : Bool) :
    maximumExtensions host=if host then 1 else 3 := by
  cases host <;> decide +kernel

#print axioms maximumExtensions_eq
end SourceCountingReduction.ISRegularizerCountingLocal
