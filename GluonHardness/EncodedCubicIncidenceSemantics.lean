import GluonHardness.EncodedCubicIncidence
import GluonHardness.CubicRibbonIncidenceAnchored
import GluonHardness.CubicRibbonIncidenceEncoded
import GluonHardness.EncodedCoalitionInputSemantics

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SourceCountingReduction.EncodedCubicIncidenceSemantics
open Color.MedialNetwork VariableSubdivision SubdivisionInterpolation CoalitionRibbonSplice
open EncodedCNFIndependent ISRegularizerSemantics CNFIndependentIncidence
open CubicRegularizerRibbon CubicRibbonIncidence

variable {N : Nat} {es : List Edge} (h : Valid N es) (R : GraphRibbon (listedGraph N es h))

include h R

theorem label_lookup (d : Dart es.length) :
    EncodedCubicIncidence.label es (finProdFinEquiv d).val=(R.label d).val := by
  rcases d with ⟨i,s⟩
  fin_cases s
  · change EncodedCubicIncidence.label es (finProdFinEquiv (i,0)).val=(R.label (i,0)).val
    rw [R.left]
    simp [EncodedCubicIncidence.label,finProdFinEquiv,listedGraph,ISRegularizerSemantics.left,
      List.getD_eq_getElem _ _ i.isLt,List.get_eq_getElem]
  · have hq : (1+2*i.val)/2=i.val := by omega
    change EncodedCubicIncidence.label es (finProdFinEquiv (i,1)).val=(R.label (i,1)).val
    rw [R.right]
    simp [EncodedCubicIncidence.label,finProdFinEquiv,listedGraph,ISRegularizerSemantics.right,hq,
      List.getD_eq_getElem _ _ i.isLt,List.get_eq_getElem]

theorem label_mem (v : Fin N) : v.val∈EncodedCubicIncidence.labels es := by
  obtain ⟨d,hd⟩ := R.surjective v
  apply List.mem_map.mpr
  exact ⟨(finProdFinEquiv d).val,List.mem_range.mpr (finProdFinEquiv d).isLt,
    (label_lookup h R d).trans (congrArg Fin.val hd)⟩

theorem representative_bound (v : Fin N) :
    EncodedCubicIncidence.representative es v.val<es.length*2 := by
  have hh := List.idxOf_lt_length_of_mem (label_mem h R v)
  simpa [EncodedCubicIncidence.labels,EncodedCubicIncidence.representative] using hh

def computedAnchor (v : Fin N) : Dart es.length :=
  finProdFinEquiv.symm ⟨EncodedCubicIncidence.representative es v.val,representative_bound h R v⟩

theorem computedAnchor_code (v : Fin N) :
    (finProdFinEquiv (computedAnchor h R v)).val=EncodedCubicIncidence.representative es v.val := by
  simp only [computedAnchor,Equiv.apply_symm_apply]

theorem computedAnchor_label (v : Fin N) : R.label (computedAnchor h R v)=v := by
  apply Fin.ext
  rw [←label_lookup h R,computedAnchor_code]
  have hb : EncodedCubicIncidence.representative es v.val < (List.map (EncodedCubicIncidence.label es) (List.range (es.length*2))).length := by simpa using representative_bound h R v
  have hh := List.getElem_idxOf (List.idxOf_lt_length_of_mem (label_mem h R v))
  change (List.map (EncodedCubicIncidence.label es) (List.range (es.length*2)))[EncodedCubicIncidence.representative es v.val] = v.val at hh
  rw [List.getElem_map,List.getElem_range] at hh
  exact hh

def computedIncidence (hd : ∀v : Fin N,degree es v.val=3) : Incidence N es.length :=
  anchoredIncidence R (computedAnchor h R) (computedAnchor_label h R)
    (fun v=>(fiber_card_degree N es h R v).trans (hd v))

theorem computedIncidence_vertex (hd : ∀v : Fin N,degree es v.val=3) (d : Dart es.length) :
    (computedIncidence h R hd d).1=R.label d := anchoredIncidence_vertex R _ _ _ d

theorem computedIncidence_rotation (hd : ∀v : Fin N,degree es v.val=3) :
    sourceRotation (computedIncidence h R hd)=R.rotation := anchored_rotation_eq R _ _ _

theorem computedIncidence_genus_zero (hd : ∀v : Fin N,degree es v.val=3) :
    CoalitionSubdivision.SourceGenusZero (computedIncidence h R hd) := anchored_genus_zero R _ _ _

theorem computedIncidence_left (hd : ∀v : Fin N,degree es v.val=3) (i : Fin es.length) :
    ((computedIncidence h R hd (i,0)).1).val=(es.get i).1 := by
  rw [computedIncidence_vertex,R.left]
  rfl

theorem computedIncidence_right (hd : ∀v : Fin N,degree es v.val=3) (i : Fin es.length) :
    ((computedIncidence h R hd (i,1)).1).val=(es.get i).2 := by
  rw [computedIncidence_vertex,R.right]
  rfl

theorem port_slot (hd : ∀v : Fin N,degree es v.val=3) (table : List Nat)
    (ht : ∀d : Dart es.length,table.getD (finProdFinEquiv d).val 0=
      (finProdFinEquiv (R.rotation d)).val) (p : Fin N × Fin 3) :
    EncodedCubicIncidence.port es table
      (finProdFinEquiv (anchoredSlot R (computedAnchor h R) p)).val=p.2.val := by
  have hc : ∀v,(fiber R v).card=3 := fun v=>(fiber_card_degree N es h R v).trans (hd v)
  have hi := Fin.val_injective.comp (finProdFinEquiv.injective.comp
    (anchoredSlot_injective R (computedAnchor h R) (computedAnchor_label h R) hc))
  have h0 : (finProdFinEquiv (anchoredSlot R (computedAnchor h R) (p.1,0))).val=
      EncodedCubicIncidence.representative es p.1.val := by
    simpa only [anchoredSlot,Fin.val_zero,pow_zero,Equiv.Perm.one_apply] using computedAnchor_code h R p.1
  have h1 : (finProdFinEquiv (anchoredSlot R (computedAnchor h R) (p.1,1))).val=
      table.getD (EncodedCubicIncidence.representative es p.1.val) 0 := by
    rw [←computedAnchor_code h R p.1,ht]
    rfl
  unfold EncodedCubicIncidence.port
  dsimp only
  rw [label_lookup h R,anchoredSlot_label R (computedAnchor h R) (computedAnchor_label h R),←h1,←h0]
  have hh0 : (finProdFinEquiv (anchoredSlot R (computedAnchor h R) p)).val=
      (finProdFinEquiv (anchoredSlot R (computedAnchor h R) (p.1,0))).val ↔ p.2=0 := by
    exact hi.eq_iff.trans (by rcases p with ⟨v,j⟩; simp)
  have hh1 : (finProdFinEquiv (anchoredSlot R (computedAnchor h R) p)).val=
      (finProdFinEquiv (anchoredSlot R (computedAnchor h R) (p.1,1))).val ↔ p.2=1 := by
    exact hi.eq_iff.trans (by rcases p with ⟨v,j⟩; simp)
  simp only [hh0,hh1]
  rcases p with ⟨v,j⟩
  fin_cases j <;> simp

theorem port_lookup (hd : ∀v : Fin N,degree es v.val=3) (table : List Nat)
    (ht : ∀d : Dart es.length,table.getD (finProdFinEquiv d).val 0=
      (finProdFinEquiv (R.rotation d)).val) (d : Dart es.length) :
    EncodedCubicIncidence.port es table (finProdFinEquiv d).val=
      (computedIncidence h R hd d).2.val := by
  obtain ⟨p,rfl⟩ := (computedIncidence h R hd).symm.surjective d
  rw [Equiv.apply_symm_apply]
  exact port_slot h R hd table ht p

theorem compile_eq_input (hd : ∀v : Fin N,degree es v.val=3) (table : List Nat)
    (ht : ∀d : Dart es.length,table.getD (finProdFinEquiv d).val 0=
      (finProdFinEquiv (R.rotation d)).val) :
    EncodedCubicIncidence.compile (N,es,table)=
      EncodedCoalitionInputSemantics.input (computedIncidence h R hd) := by
  apply Prod.ext
  · rfl
  apply List.ext_getElem
  · simp [EncodedCubicIncidence.compile,EncodedCoalitionInputSemantics.input]
  · intro i hi hj
    have hib : i<es.length*2 := by simpa [EncodedCubicIncidence.compile] using hi
    let d : Dart es.length := finProdFinEquiv.symm ⟨i,hib⟩
    have he : (finProdFinEquiv d).val=i := congrArg Fin.val (finProdFinEquiv.apply_symm_apply ⟨i,hib⟩)
    simp only [EncodedCubicIncidence.compile,EncodedCoalitionInputSemantics.input,
      List.getElem_map,List.getElem_range,List.getElem_ofFn]
    apply Prod.ext
    · have hh := (label_lookup h R d).trans (congrArg Fin.val (computedIncidence_vertex h R hd d)).symm
      simpa only [he] using hh
    · simpa only [he] using port_lookup h R hd table ht d

#print axioms compile_eq_input
#print axioms computedIncidence_genus_zero
end SourceCountingReduction.EncodedCubicIncidenceSemantics
