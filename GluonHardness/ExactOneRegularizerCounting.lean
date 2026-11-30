import GluonHardness.CNFOrderedDeficitCounting
import GluonHardness.ClauseRibbonCompiler

/-! Constant extension multiplicity for the actual four-clause exact-one source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SourceCountingReduction.ExactOneRegularizerCounting
open Cslib.Logic.PL
open scoped BigOperators
open CNFIndependentFormula CNFIndependentKernel CNFIndependentGraph
open CNFOrderedCountingGraph CNFOrderedDeficitCounting

 theorem witness_satisfies {φ : CNF Nat} {t : List Nat} (C : CNFOrderedSemantics.Certificate φ t)
    (w : CNFIndependentCounting.Witness (CNFOrderedSemantics.data C)) :
    φ.eval (CNFOrderedCounting.extend C w.1)=true := by
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro c hc
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hc
  let o := (w.2 j).val
  have hp := (w.2 j).property
  have hlabel : ((occs φ).get o).1=j.val := congrArg Fin.val hp.1
  have hm := ((mem_occs φ _ _).mp (List.get_mem (occs φ) o)).2
  rw [hlabel,List.getD_eq_getElem _ _ j.isLt,←List.get_eq_getElem,hj] at hm
  apply (Clause.eval_eq_true_iff _ _).mpr
  refine ⟨((occs φ).get o).2,hm,?_⟩
  exact (CNFOrderedCounting.extend_lookup C w.1 o).trans hp.2

 theorem clause_deficit_sums (ψ : CNF Nat) (hψ : ∀c∈ψ,c.length=3) :
    ((ExactOneToOrdinarySAT.compile ψ).map (fun c=>3-c.length)).sum=3*ψ.length ∧
    ((ExactOneToOrdinarySAT.compile ψ).map (fun c=>c.length*(3-c.length))).sum=6*ψ.length := by
  induction ψ with
  | nil => simp [ExactOneToOrdinarySAT.compile]
  | cons c ψ ih =>
    have hc := hψ c (by simp)
    have ht := ih (fun d hd=>hψ d (by simp [hd]))
    obtain ⟨a,b,d,rfl⟩ := List.length_eq_three.mp hc
    simp only [ExactOneToOrdinarySAT.compile,List.flatMap_cons,List.map_append,List.sum_append]
    change 3+((ExactOneToOrdinarySAT.compile ψ).map (fun c=>3-c.length)).sum=3*(ψ.length+1) ∧
      6+((ExactOneToOrdinarySAT.compile ψ).map (fun c=>c.length*(3-c.length))).sum=6*(ψ.length+1)
    omega

 theorem unselected_deficits_witness (ψ : CNF Nat) (hψ : ∀c∈ψ,c.length=3) {t : List Nat}
    (C : CNFOrderedSemantics.Certificate (ExactOneToOrdinarySAT.compile ψ) t)
    (w : CNFIndependentCounting.Witness (CNFOrderedSemantics.data C)) :
    Fintype.card {d : Fin (EncodedISRegularizer.deficits (3*(occs (ExactOneToOrdinarySAT.compile ψ)).length)
      (EncodedOrderedCNF.graph (occs (ExactOneToOrdinarySAT.compile ψ)) t)).length //
      witnessSelection C w (ISRegularizerSemantics.attach _ _ d)=false}=7*ψ.length := by
  have hs := witness_satisfies C w
  rw [ExactOneToOrdinarySAT.compile_eval ψ hψ] at hs
  have hf := (ExactOneToOrdinarySATCounting.literalCounts_compile ψ hψ _ hs).2
  have hd := deficit_identity C w
  have hl := clause_deficit_sums ψ hψ
  simp only [List.get_eq_getElem] at hd
  rw [Fin.sum_univ_fun_getElem (ExactOneToOrdinarySAT.compile ψ) (fun c=>3-c.length),
    Fin.sum_univ_fun_getElem (ExactOneToOrdinarySAT.compile ψ) (fun c=>c.length*(3-c.length))] at hd
  rw [hf,hl.1,hl.2] at hd
  omega

 theorem unselected_deficits (ψ : CNF Nat) (hψ : ∀c∈ψ,c.length=3) {t : List Nat}
    (C : CNFOrderedSemantics.Certificate (ExactOneToOrdinarySAT.compile ψ) t)
    (s : Sets (3*(occs (ExactOneToOrdinarySAT.compile ψ)).length)
      (EncodedOrderedCNF.graph (occs (ExactOneToOrdinarySAT.compile ψ)) t)
      ((occs (ExactOneToOrdinarySAT.compile ψ)).length+(ExactOneToOrdinarySAT.compile ψ).length)) :
    Fintype.card {d : Fin (EncodedISRegularizer.deficits (3*(occs (ExactOneToOrdinarySAT.compile ψ)).length)
      (EncodedOrderedCNF.graph (occs (ExactOneToOrdinarySAT.compile ψ)) t)).length //
      s.val (ISRegularizerSemantics.attach _ _ d)=false}=7*ψ.length := by
  let a := (CNFOrderedCountingGraph.saturatedEquiv C) s
  let w := CNFIndependentCounting.toWitness (CNFOrderedSemantics.data C) a
  have he : witnessSelection C w=s.val := by
    funext v
    obtain ⟨u,rfl⟩ := (numbering _).surjective v
    change witnessSelection C w (number u)=s.val (number u)
    rw [witnessSelection_number]
    change CNFIndependentCounting.selection _ (CNFIndependentCounting.toWitness _ a) u=s.val (number u)
    rw [CNFIndependentCounting.selection_toWitness]
    rfl
  rw [←he]
  exact unselected_deficits_witness ψ hψ C w

 theorem size_bound {φ : CNF Nat} {t : List Nat} (C : CNFOrderedSemantics.Certificate φ t)
    (s : Fin (3*(occs φ).length) → Bool)
    (hs : EdgeIndependent (EncodedOrderedCNF.graph (occs φ) t) (CNFOrderedCountingGraph.extend s)) :
    selectedCount (3*(occs φ).length) (CNFOrderedCountingGraph.extend s)≤(occs φ).length+φ.length := by
  rw [←size_eq_count]
  exact CNFIndependentKernel.size_le _ _ ((CNFOrderedSemantics.independent_iff C _).mp hs)

 theorem regularized_count (ψ : CNF Nat) (hψ : ∀c∈ψ,c.length=3) {t : List Nat}
    (C : CNFOrderedSemantics.Certificate (ExactOneToOrdinarySAT.compile ψ) t) :
    let x := EncodedOrderedCNF.compile (ExactOneToOrdinarySAT.compile ψ,t)
    let y := EncodedISRegularizer.compile x
    count y.1 y.2.1 y.2.2=3^(7*ψ.length)*2^ψ.length*ψ.oneModelCount := by
  dsimp only [EncodedISRegularizer.compile,EncodedOrderedCNF.compile,EncodedCNFIndependent.threshold]
  change count _ _ _=_
  rw [ISRegularizerCountingGraph.constant_factor _ _ (CNFOrderedDegree.edge_valid C) _ (size_bound C)
    (7*ψ.length) (unselected_deficits ψ hψ C)]
  rw [CNFOrderedCountingGraph.count_eq C,CNFOrderedCounting.compiled_cardinality ψ hψ C]
  exact (Nat.mul_assoc _ _ _).symm

 theorem fromSAT_count (φ : CNF Nat) {t : List Nat}
    (C : CNFOrderedSemantics.Certificate (ExactOneToOrdinarySAT.fromSAT φ) t) :
    let x := EncodedOrderedCNF.compile (ExactOneToOrdinarySAT.fromSAT φ,t)
    let y := EncodedISRegularizer.compile x
    count y.1 y.2.1 y.2.2=
      3^(7*(SourceCountingReduction.compile φ).1.length)*2^(SourceCountingReduction.compile φ).1.length*
        Cslib.Complexity.SharpSAT φ := by
  rw [←SourceCountingReduction.count_compile φ]
  exact regularized_count _ (fun c hc=>((SourceCountingReduction.syntax_compile φ).1 c hc).1) C

#print axioms fromSAT_count
end SourceCountingReduction.ExactOneRegularizerCounting
