import GluonHardness.ActualWeightedThreshold

/-! Literal coalition parameters. Class labels are supplied source data; no
runtime is assumed for the semantic graph compiler. -/
namespace SourceCountingReduction.ActualCoalitionParameters
open RationalInterpolationRuntime ActualClassedRecovery
abbrev Sizes := (Nat × Nat) × Nat
abbrev Input := Sizes × (List Nat × List Fraction)

def coefficient (N : Nat) : Int := (N+1 : Nat)
def vertices (N M : Nat) : Nat := N*7+M*10

def base (N M : Nat) : Fraction :=
  (EncodedHistogramEnumeration.power 64 (vertices N M)+1,1)

def weights (N : Nat) : Seven Int :=
  (coefficient N,1,Int.negSucc (3*N+2),(2*(N+1) : Nat),
    Int.negSucc (2*N+1),Int.negSucc (8*N+7),Int.negSucc N)

def threshold (N M K : Nat) : Int := ((N+1)*(3*N+16*M)+K : Nat)

def parameters (p : Sizes) (classes : List Nat) : ActualWeightedThreshold.Parameters :=
  ((base p.1.1 p.1.2,weights p.1.1),(threshold p.1.1 p.1.2 p.2,classes))

def decide (x : Input) : Bool :=
  ActualWeightedThreshold.decideThreshold (parameters x.1 x.2.1,x.2.2)

theorem coefficient_gt (N : Nat) : (N : Int)<coefficient N := by
  simp [coefficient]

theorem base_valid (N M : Nat) : (base N M).2≠0 := by
  change (1 : Int)≠0
  decide

theorem base_value (N M : Nat) : value (base N M)=(64 : Rat)^(N*7+M*10)+1 := by
  simp [base,value,vertices,EncodedHistogramEnumeration.power]

theorem base_gt_one (N M : Nat) : 1<value (base N M) := by
  rw [base_value]
  have h : (1 : Rat)≤(64 : Rat)^(N*7+M*10) := one_le_pow₀ (by norm_num)
  linarith

theorem base_gt_card (N M : Nat) : (64 : Rat)^(N*7+M*10)<value (base N M) := by
  rw [base_value]
  linarith

theorem threshold_eq (N M K : Nat) :
    threshold N M K=coefficient N*(3*(N : Int)+16*(M : Int))+(K : Int) := by
  simp [threshold,coefficient]

#print axioms coefficient_gt
#print axioms base_value
#print axioms base_gt_card
#print axioms threshold_eq
end SourceCountingReduction.ActualCoalitionParameters
