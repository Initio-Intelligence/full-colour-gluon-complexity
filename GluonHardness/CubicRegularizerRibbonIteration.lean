import GluonHardness.CubicRegularizerRibbonEncoded

/-! The attachment is iterated over the literal degree-deficit list of the
existing executable compiler. Repeated entries attach distinct fresh gadgets. -/
noncomputable section
namespace SourceCountingReduction.CubicRegularizerRibbon
open Color.MedialNetwork VariableSubdivision SubdivisionInterpolation
open EncodedCNFIndependent EncodedISRegularizer ISRegularizerSemantics

def prefixEdges (N : Nat) (es : List Edge) (vs : List Nat) (k : Nat) : List Edge :=
  es ++ (List.range k).flatMap (fun d => gadgetEdges N (vs.getD d 0) d)

theorem prefix_zero (N : Nat) (es : List Edge) (vs : List Nat) :
    prefixEdges N es vs 0 = es := by simp [prefixEdges]

theorem gadget_shift (N v k : Nat) : gadgetEdges (N+5*k) v 0 = gadgetEdges N v k := by
  simp [gadgetEdges]

theorem prefix_succ (N : Nat) (es : List Edge) (vs : List Nat) (k : Nat) :
    prefixEdges N es vs (k+1) =
      appendEdges (N+5*k) (prefixEdges N es vs k) (vs.getD k 0) := by
  simp [prefixEdges,List.range_succ,appendEdges,gadget_shift,List.append_assoc]

theorem getD_lt (N : Nat) (vs : List Nat) (hv : ∀ v∈vs,v<N)
    (k : Nat) (hk : k<vs.length) : vs.getD k 0<N := by
  rw [List.getD_eq_getElem _ _ hk]
  exact hv _ (List.getElem_mem hk)

theorem prefix_valid (N : Nat) (es : List Edge) (h : Valid N es)
    (vs : List Nat) (hv : ∀ v∈vs,v<N) (k : Nat) (hk : k≤vs.length) :
    Valid (N+5*k) (prefixEdges N es vs k) := by
  induction k with
  | zero => simpa [prefix_zero] using h
  | succ k ih =>
    have hk' : k<vs.length := by omega
    let v : Fin (N+5*k) := ⟨vs.getD k 0,by have := getD_lt N vs hv k hk'; omega⟩
    have hh := append_valid (N+5*k) (prefixEdges N es vs k) (ih (by omega)) v
    simpa only [prefix_succ,Nat.mul_add,Nat.mul_one,Nat.add_assoc] using hh

theorem listedRibbon_congr {N M : Nat} {es fs : List Edge}
    (h : Valid N es) (h' : Valid M fs) (hn : N=M) (he : es=fs)
    (hr : Nonempty (GraphRibbon (listedGraph N es h))) :
    Nonempty (GraphRibbon (listedGraph M fs h')) := by
  subst M
  subst fs
  exact hr

theorem prefix_ribbon (N : Nat) (es : List Edge) (h : Valid N es)
    (R : GraphRibbon (listedGraph N es h)) (vs : List Nat) (hv : ∀ v∈vs,v<N)
    (k : Nat) (hk : k≤vs.length) :
    Nonempty (GraphRibbon (listedGraph (N+5*k) (prefixEdges N es vs k)
      (prefix_valid N es h vs hv k hk))) := by
  induction k with
  | zero => exact listedRibbon_congr h _ (by omega) (prefix_zero N es vs).symm ⟨R⟩
  | succ k ih =>
    have hk' : k<vs.length := by omega
    let v : Fin (N+5*k) := ⟨vs.getD k 0,by have := getD_lt N vs hv k hk'; omega⟩
    obtain ⟨S⟩ := ih (by omega)
    have hh := appendRibbon (N+5*k) (prefixEdges N es vs k)
      (prefix_valid N es h vs hv k (by omega)) S v
    exact listedRibbon_congr _ _ (by omega) (prefix_succ N es vs k).symm ⟨hh⟩

theorem regularized_valid (N : Nat) (es : List Edge) (h : Valid N es) :
    Valid (N+5*(deficits N es).length) (EncodedISRegularizer.graph N es) := by
  exact prefix_valid N es h (deficits N es) (mem_deficits N es) _ le_rfl

/-- A ribbon on the actual compiler output, including repeated deficit entries.
A source `GraphRibbon` supplies incidence witnesses for every source vertex;
the empty zero-vertex input is handled by the induction base. -/
def regularizedRibbon (N : Nat) (es : List Edge) (h : Valid N es)
    (R : GraphRibbon (listedGraph N es h)) :
    GraphRibbon (listedGraph (N+5*(deficits N es).length) (EncodedISRegularizer.graph N es)
      (regularized_valid N es h)) :=
  Classical.choice (prefix_ribbon N es h R (deficits N es) (mem_deficits N es) _ le_rfl)

#print axioms regularized_valid
#print axioms regularizedRibbon
end SourceCountingReduction.CubicRegularizerRibbon
