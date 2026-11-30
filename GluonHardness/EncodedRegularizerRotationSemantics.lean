import GluonHardness.CubicRegularizerRibbonTable
import GluonHardness.EncodedCubicIncidenceSemantics

/-! The numeric iteration realizes an explicitly anchored planar ribbon on the
literal output of the existing regularizer. Its table is executed independently
of all semantic choice functions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SourceCountingReduction.EncodedRegularizerRotationSemantics
open Color.MedialNetwork VariableSubdivision SubdivisionInterpolation
open EncodedCNFIndependent EncodedISRegularizer ISRegularizerSemantics
open CubicRegularizerRibbon EncodedRegularizerRotation EncodedCubicIncidenceSemantics

def HasTable (N : Nat) (es : List Edge) (h : Valid N es) (table : List Nat) : Prop :=
  ∃ R : GraphRibbon (listedGraph N es h),
    ∀d : Dart es.length,table.getD (finProdFinEquiv d).val 0=(finProdFinEquiv (R.rotation d)).val

theorem table_congr {N M : Nat} {es fs : List Edge} {a b : List Nat}
    (h : Valid N es) (h' : Valid M fs) (hn : N=M) (he : es=fs) (ht : a=b)
    (hr : HasTable N es h a) : HasTable M fs h' b := by
  subst M
  subst fs
  subst b
  exact hr

theorem state_succ_table (N : Nat) (es : List Edge) (table : List Nat) (k : Nat) :
    (state (N,es,table) (k+1)).2=
      attachTable (graphPrefix N es k).length
        (EncodedCubicIncidence.representative (graphPrefix N es k) ((deficits N es).getD k 0))
        (state (N,es,table) k).2 := by
  change ((step (N,es,table))^[k+1] (0,table)).2=_
  rw [Function.iterate_succ_apply']
  change (step (N,es,table) (state (N,es,table) k)).2=_
  simp only [step,state_index]

theorem state_hasTable (N : Nat) (es : List Edge) (h : Valid N es)
    (R : GraphRibbon (listedGraph N es h)) (table : List Nat)
    (ht : ∀d : Dart es.length,table.getD (finProdFinEquiv d).val 0=(finProdFinEquiv (R.rotation d)).val)
    (k : Nat) (hk : k≤(deficits N es).length) :
    HasTable (N+5*k) (graphPrefix N es k)
      (prefix_valid N es h (deficits N es) (mem_deficits N es) k hk) (state (N,es,table) k).2 := by
  induction k with
  | zero =>
    apply table_congr h _ (by omega) (prefix_zero N es (deficits N es)).symm rfl
    exact ⟨R,ht⟩
  | succ k ih =>
    have hk' : k<(deficits N es).length := by omega
    let hpre := prefix_valid N es h (deficits N es) (mem_deficits N es) k (by omega)
    obtain ⟨S,hS⟩ := ih (by omega)
    let v : Fin (N+5*k) := ⟨(deficits N es).getD k 0,by
      have := getD_lt N (deficits N es) (mem_deficits N es) k hk'; omega⟩
    let a := computedAnchor hpre S v
    have ha : S.label a=v := computedAnchor_label hpre S v
    have hh : HasTable ((N+5*k)+5) (appendEdges (N+5*k) (graphPrefix N es k) v.val)
        (append_valid _ _ hpre v)
        (attachTable (graphPrefix N es k).length
          (EncodedCubicIncidence.representative (graphPrefix N es k) v.val) (state (N,es,table) k).2) := by
      refine ⟨appendRibbonAt _ _ hpre S v a ha,?_⟩
      intro d
      have he := append_table_lookup _ _ hpre S v a ha _ hS d
      rw [computedAnchor_code] at he
      exact he
    apply table_congr _ _ (by omega) (prefix_succ N es (deficits N es) k).symm
      (state_succ_table N es table k).symm hh

theorem compile_hasTable (N : Nat) (es : List Edge) (h : Valid N es)
    (R : GraphRibbon (listedGraph N es h)) (table : List Nat)
    (ht : ∀d : Dart es.length,table.getD (finProdFinEquiv d).val 0=(finProdFinEquiv (R.rotation d)).val) :
    HasTable (N+5*(deficits N es).length) (EncodedISRegularizer.graph N es)
      (regularized_valid N es h) (EncodedRegularizerRotation.compile (N,es,table)) :=
  state_hasTable N es h R table ht _ le_rfl

def compiledRibbon (N : Nat) (es : List Edge) (h : Valid N es)
    (R : GraphRibbon (listedGraph N es h)) (table : List Nat)
    (ht : ∀d : Dart es.length,table.getD (finProdFinEquiv d).val 0=(finProdFinEquiv (R.rotation d)).val) :
    GraphRibbon (listedGraph (N+5*(deficits N es).length) (EncodedISRegularizer.graph N es)
      (regularized_valid N es h)) := Classical.choose (compile_hasTable N es h R table ht)

theorem compiledRibbon_lookup (N : Nat) (es : List Edge) (h : Valid N es)
    (R : GraphRibbon (listedGraph N es h)) (table : List Nat)
    (ht : ∀d : Dart es.length,table.getD (finProdFinEquiv d).val 0=(finProdFinEquiv (R.rotation d)).val)
    (d : Dart (EncodedISRegularizer.graph N es).length) :
    (EncodedRegularizerRotation.compile (N,es,table)).getD (finProdFinEquiv d).val 0=
      (finProdFinEquiv ((compiledRibbon N es h R table ht).rotation d)).val :=
  Classical.choose_spec (compile_hasTable N es h R table ht) d

#print axioms compile_hasTable
#print axioms compiledRibbon_lookup
end SourceCountingReduction.EncodedRegularizerRotationSemantics
