import GluonHardness.EncodedISRegularizer
import GluonHardness.CNFIndependentIncidence
import GluonHardness.IndependentSetRegularizer

/-! Exact semantics of the literal numbered degree-deficit completion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SourceCountingReduction.ISRegularizerSemantics
open scoped BigOperators
open EncodedCNFIndependent EncodedISRegularizer CNFIndependentGraph
open CNFIndependentIncidence

theorem edgeDegree_eq (es : List Edge) (v : Nat) : edgeDegree es v=degree es v := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold edgeDegree at *
    simp only [degree,List.map_cons,List.sum_cons] at *
    by_cases h:e.1=v <;> by_cases h':e.2=v <;> simp [h,h',hit] at * <;> omega

theorem mem_deficits (N : Nat) (es : List Edge) (v : Nat) (hv : v∈deficits N es) : v<N := by
  obtain ⟨a,ha,hv⟩ := List.mem_flatMap.mp hv
  have he := (List.mem_replicate.mp hv).2
  subst v
  exact List.mem_range.mp ha

def attach (N : Nat) (es : List Edge) (d : Fin (deficits N es).length) : Fin N :=
  ⟨(deficits N es).get d,mem_deficits _ _ _ (List.get_mem _ _)⟩

def number {N D : Nat} : IndependentSetRegularizer.Vertex N D → Fin (N+5*D)
  | .inl a => ⟨a.val,by omega⟩
  | .inr (d,a) => ⟨N+5*d.val+a.val,by omega⟩

def decode {N D : Nat} (v : Fin (N+5*D)) : IndependentSetRegularizer.Vertex N D :=
  if h:v.val<N then .inl ⟨v.val,h⟩
  else .inr (⟨(v.val-N)/5,by omega⟩,⟨(v.val-N)%5,by omega⟩)

def numbering (N D : Nat) : IndependentSetRegularizer.Vertex N D ≃ Fin (N+5*D) where
  toFun := number
  invFun := decode
  left_inv := by
    intro v
    rcases v with a|⟨d,a⟩
    · simp [decode,number,a.isLt]
    · simp only [decode,number]
      rw [dite_eq_right (by omega)]
      congr 2 <;> apply Fin.ext <;> dsimp <;> omega
  right_inv := by
    intro v
    apply Fin.ext
    unfold decode
    split <;> simp only [number]
    omega

theorem localEdges_eq : localEdges=IndependentSetRegularizer.edges.map (fun e => (e.1.val,e.2.val)) := rfl

def Valid (N : Nat) (es : List Edge) : Prop := ∀e∈es,e.1<N ∧ e.2<N ∧ e.1≠e.2

def left (N : Nat) (es : List Edge) (h : Valid N es) (i : Fin es.length) : Fin N :=
  ⟨(es.get i).1,(h _ (List.get_mem _ _)).1⟩
def right (N : Nat) (es : List Edge) (h : Valid N es) (i : Fin es.length) : Fin N :=
  ⟨(es.get i).2,(h _ (List.get_mem _ _)).2.1⟩

theorem independent_iff (N : Nat) (es : List Edge) (h : Valid N es) (s : Nat → Bool) :
    EdgeIndependent (EncodedISRegularizer.graph N es) s ↔
      IndependentSetRegularizer.compiledIndependent (left N es h) (right N es h) (attach N es)
        (fun v => s (number v).val) := by
  constructor
  · intro hs
    refine ⟨?_,?_,?_⟩
    · intro i
      exact hs _ (List.mem_append_left _ (List.get_mem es i))
    · intro d e he
      apply hs (N+5*d.val+e.1.val,N+5*d.val+e.2.val)
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨d.val,List.mem_range.mpr d.isLt,List.mem_append_left _ ?_⟩
      apply List.mem_map.mpr
      refine ⟨(e.1.val,e.2.val),?_,rfl⟩
      rw [localEdges_eq]
      exact List.mem_map.mpr ⟨e,he,rfl⟩
    · intro d
      have hh : (deficits N es).getD d.val 0=(attach N es d).val := by simp [attach]
      have hm : ((attach N es d).val,N+5*d.val)∈EncodedISRegularizer.graph N es := by
        apply List.mem_append_right
        apply List.mem_flatMap.mpr
        refine ⟨d.val,List.mem_range.mpr d.isLt,?_⟩
        apply List.mem_append_right
        exact List.mem_singleton.mpr (Prod.ext hh.symm rfl)
      exact hs _ hm
  · intro hs e he
    rcases List.mem_append.mp he with he|he
    · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp he
      exact hs.1 i
    · obtain ⟨d,hd,he⟩ := List.mem_flatMap.mp he
      let i : Fin (deficits N es).length := ⟨d,List.mem_range.mp hd⟩
      rcases List.mem_append.mp he with he|he
      · obtain ⟨e',he',rfl⟩ := List.mem_map.mp he
        rw [localEdges_eq] at he'
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he'
        exact hs.2.1 i a ha
      · have he' : e=((deficits N es).getD d 0,N+5*d) := by simpa using he
        rw [he']
        have hh := hs.2.2 i
        rw [List.getD_eq_getElem _ _ (List.mem_range.mp hd)]
        simpa [number,attach,i] using hh

theorem selectedCount_eq_sum (N : Nat) (s : Nat → Bool) :
    selectedCount N s=∑ v : Fin N,if s v.val then 1 else 0 := by
  simp only [selectedCount,Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter]

theorem totalSize_number (N D : Nat) (s : Nat → Bool) :
    IndependentSetRegularizer.totalSize (fun v : IndependentSetRegularizer.Vertex N D => s (number v).val)=
      selectedCount (N+5*D) s := by
  rw [selectedCount_eq_sum]
  exact Equiv.sum_comp (numbering N D) (fun v => if s v.val then (1:Nat) else 0)

theorem number_selection_surjective (N D : Nat) :
    Function.Surjective (fun s : Nat → Bool => fun v : IndependentSetRegularizer.Vertex N D => s (number v).val) := by
  intro s
  refine ⟨fun n => if h:n<N+5*D then s ((numbering N D).symm ⟨n,h⟩) else false,?_⟩
  funext v
  simp only [dite_eq_left (number v).isLt]
  exact congrArg s ((numbering N D).symm_apply_apply v)

theorem finite_threshold (N : Nat) (es : List Edge) (h : Valid N es) (K : Nat) :
    (∃ s : Nat → Bool,EdgeIndependent es s ∧ K≤selectedCount N s) ↔
    (∃ s : Fin N → Bool,(∀ i,¬(s (left N es h i)=true ∧ s (right N es h i)=true)) ∧
      K≤∑ v,if s v then 1 else 0) := by
  constructor
  · rintro ⟨s,hs,hk⟩
    exact ⟨fun v=>s v.val,fun i=>hs _ (List.get_mem _ _),by simpa only [selectedCount_eq_sum] using hk⟩
  · rintro ⟨s,hs,hk⟩
    let t : Nat → Bool := fun n=>if hn:n<N then s ⟨n,hn⟩ else false
    have ht (v : Fin N) : t v.val=s v := by simp [t,v.isLt]
    refine ⟨t,?_,?_⟩
    · intro e he
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp he
      change ¬(t (left N es h i).val=true ∧ t (right N es h i).val=true)
      simpa only [ht] using hs i
    · rw [selectedCount_eq_sum]
      simpa only [ht] using hk

/-- Exact threshold shift for the literal numbered attachment compiler. -/
theorem threshold_equivalence (N : Nat) (es : List Edge) (h : Valid N es) (K : Nat) :
    (∃ s : Nat → Bool,EdgeIndependent (EncodedISRegularizer.graph N es) s ∧
      K+2*(deficits N es).length≤selectedCount (N+5*(deficits N es).length) s) ↔
    (∃ s : Nat → Bool,EdgeIndependent es s ∧ K≤selectedCount N s) := by
  rw [finite_threshold N es h K]
  rw [←IndependentSetRegularizer.threshold_equivalence (left N es h) (right N es h) (attach N es) K]
  constructor
  · rintro ⟨s,hs,hk⟩
    exact ⟨fun v=>s (number v).val,(independent_iff N es h s).mp hs,
      by simpa only [totalSize_number] using hk⟩
  · rintro ⟨s,hs,hk⟩
    obtain ⟨t,ht⟩ := number_selection_surjective N (deficits N es).length s
    dsimp only at ht
    refine ⟨t,(independent_iff N es h t).mpr (ht ▸ hs),?_⟩
    rw [←totalSize_number,ht]
    exact hk

#print axioms numbering
#print axioms independent_iff
#print axioms threshold_equivalence
end SourceCountingReduction.ISRegularizerSemantics
