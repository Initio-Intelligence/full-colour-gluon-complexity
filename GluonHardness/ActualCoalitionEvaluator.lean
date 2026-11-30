import Mathlib.Tactic.FinCases
import GluonHardness.EncodedCoalition
import GluonHardness.EncodedSubdivision
import GluonHardness.ActualPrimalEvaluator
import GluonHardness.ActualCoalitionParameters

/-! Executable composition; semantic correspondence with source ribbons is
proved separately. All path exponents are bounded by the seven-entry table. -/
namespace SourceCountingReduction.ActualCoalitionEvaluator
open RationalInterpolationRuntime
abbrev Input := EncodedCoalition.Input × Nat

def classPower (B c : Nat) : Nat := [1,B,B^2,B^3,B^4,B^5,B^6].getD c 1

def subdivisionInput (g : EncodedCoalition.Output) (j : Nat) : EncodedSubdivision.Input :=
  (g.1,(g.2.1,((g.2.2.1.map (fun c => 2*((j+1)*classPower (g.2.1.length+1) c)-1)),g.2.2.2)))

def sampleGraph (g : EncodedCoalition.Output) (j : Nat) : EncodedSubdivision.Output :=
  EncodedSubdivision.compile (subdivisionInput g j)

def physicalInput (g : EncodedSubdivision.Output) : ActualPrimalEvaluator.Input :=
  ((g.2.1.length,g.2.2),g.1)

def count (f : SharedPhysicalQuery.Query → Fraction) (g : EncodedSubdivision.Output) : Fraction :=
  (ActualPrimalEvaluator.recover f (physicalInput g),1)

def answers (f : SharedPhysicalQuery.Query → Fraction) (g : EncodedCoalition.Output) : List Fraction :=
  (List.range (ActualClassedRecovery.sampleCount g.2.1.length)).map (fun j => count f (sampleGraph g j))

def decide (f : SharedPhysicalQuery.Query → Fraction) (x : Input) : Bool :=
  let g := EncodedCoalition.compile x.1
  ActualCoalitionParameters.decide ((x.1.1,x.2),(g.2.2.1,answers f g))
theorem classPower_eq (B : Nat) (c : Fin 7) : classPower B c.val=B^c.val := by
  fin_cases c <;> simp [classPower]

#print axioms classPower_eq
end SourceCountingReduction.ActualCoalitionEvaluator
