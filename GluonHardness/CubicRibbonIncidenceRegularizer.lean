import GluonHardness.CubicRibbonIncidenceEncoded
import GluonHardness.ISRegularizerDegree

/-! The actual cubic degree-deficit compiler supplies the exact incidence type
used by the physical ribbon reduction, with all literal endpoints preserved. -/
noncomputable section
namespace SourceCountingReduction.CubicRegularizerRibbon
open Color.MedialNetwork VariableSubdivision SubdivisionInterpolation
open EncodedCNFIndependent EncodedISRegularizer ISRegularizerSemantics CNFIndependentIncidence

variable (N : Nat) (es : List Edge) (h : Valid N es)
  (R : GraphRibbon (listedGraph N es h)) (hd : ∀v : Fin N,degree es v.val≤3)

def regularizedIncidence : CoalitionRibbonSplice.Incidence
    (N+5*(deficits N es).length) (EncodedISRegularizer.graph N es).length :=
  cubicIncidence _ _ (regularized_valid N es h) (regularizedRibbon N es h R)
    (ISRegularizerDegree.degree_three N es h hd)

theorem regularizedIncidence_left (i : Fin (EncodedISRegularizer.graph N es).length) :
    ((regularizedIncidence N es h R hd (i,0)).1).val=((EncodedISRegularizer.graph N es).get i).1 :=
  cubicIncidence_left _ _ _ _ _ i

theorem regularizedIncidence_right (i : Fin (EncodedISRegularizer.graph N es).length) :
    ((regularizedIncidence N es h R hd (i,1)).1).val=((EncodedISRegularizer.graph N es).get i).2 :=
  cubicIncidence_right _ _ _ _ _ i

theorem regularizedIncidence_genus_zero :
    CoalitionSubdivision.SourceGenusZero (regularizedIncidence N es h R hd) :=
  cubicIncidence_genus_zero _ _ _ _ _

#print axioms regularizedIncidence
#print axioms regularizedIncidence_genus_zero
end SourceCountingReduction.CubicRegularizerRibbon
