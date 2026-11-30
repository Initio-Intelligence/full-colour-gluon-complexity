import GluonHardness.CubicRibbonIncidence

/-! The literal multigraph degree counts the dart-label fibers, with every list
position counted separately. -/
noncomputable section
namespace SourceCountingReduction.CubicRegularizerRibbon
open Color.MedialNetwork VariableSubdivision SubdivisionInterpolation
open EncodedCNFIndependent EncodedISRegularizer ISRegularizerSemantics
open CNFIndependentIncidence CubicRibbonIncidence
open scoped BigOperators

theorem list_sum_get {α : Type*} (es : List α) (f : α → Nat) :
    (∑i : Fin es.length,f (es.get i))=(es.map f).sum := by
  rw [←Fin.sum_ofFn]
  simpa only [List.get_eq_getElem,List.ofFn_getElem_eq_map]

theorem fiber_card_degree (N : Nat) (es : List Edge) (h : Valid N es)
    (R : GraphRibbon (listedGraph N es h)) (v : Fin N) :
    (fiber R v).card=degree es v.val := by
  rw [fiber,Finset.card_eq_sum_ones,Finset.sum_filter]
  change (∑d : Fin es.length × Fin 2,if R.label d=v then 1 else 0)=_
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,R.left,R.right]
  change (∑i : Fin es.length,((if ISRegularizerSemantics.left N es h i=v then 1 else 0)+
    (if ISRegularizerSemantics.right N es h i=v then 1 else 0)))=_
  simp only [Fin.ext_iff,ISRegularizerSemantics.left,ISRegularizerSemantics.right]
  exact list_sum_get es (hit v.val)

def cubicIncidence (N : Nat) (es : List Edge) (h : Valid N es)
    (R : GraphRibbon (listedGraph N es h)) (hd : ∀v : Fin N,degree es v.val=3) :
    CoalitionRibbonSplice.Incidence N es.length :=
  incidence R (fun v=>(fiber_card_degree N es h R v).trans (hd v))

theorem cubicIncidence_left (N : Nat) (es : List Edge) (h : Valid N es)
    (R : GraphRibbon (listedGraph N es h)) (hd : ∀v : Fin N,degree es v.val=3) (i : Fin es.length) :
    ((cubicIncidence N es h R hd (i,0)).1).val=(es.get i).1 :=
  congrArg Fin.val (incidence_left R _ i)

theorem cubicIncidence_right (N : Nat) (es : List Edge) (h : Valid N es)
    (R : GraphRibbon (listedGraph N es h)) (hd : ∀v : Fin N,degree es v.val=3) (i : Fin es.length) :
    ((cubicIncidence N es h R hd (i,1)).1).val=(es.get i).2 :=
  congrArg Fin.val (incidence_right R _ i)

theorem cubicIncidence_genus_zero (N : Nat) (es : List Edge) (h : Valid N es)
    (R : GraphRibbon (listedGraph N es h)) (hd : ∀v : Fin N,degree es v.val=3) :
    CoalitionSubdivision.SourceGenusZero (cubicIncidence N es h R hd) :=
  CubicRibbonIncidence.genus_zero R _

#print axioms cubicIncidence
#print axioms cubicIncidence_genus_zero
end SourceCountingReduction.CubicRegularizerRibbon
