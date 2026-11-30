import GluonHardness.PathSequenceColoring
import GluonHardness.ClassedSubdivision

/-! A finite edge-list compiler for independently subdivided source edges. -/
noncomputable section
namespace VariableSubdivision
open SubdivisionInterpolation

abbrev Vertices {e : Nat} (v : Nat) (extra : Fin e → Nat) :=
  Fin v ⊕ (Σ i : Fin e, Fin (extra i))
abbrev Edges {e : Nat} (extra : Fin e → Nat) := Σ i : Fin e,Fin (extra i+1)

def position {v e : Nat} (g : EdgeList v e) (extra : Fin e → Nat) (i : Fin e) :
    Fin (extra i+2) → Vertices v extra :=
  Fin.cases (.inl (g.left i)) (Fin.lastCases (.inl (g.right i)) (fun j => .inr ⟨i,j⟩))

@[simp] theorem position_zero {v e : Nat} (g : EdgeList v e) (extra : Fin e → Nat) (i : Fin e) :
    position g extra i 0=.inl (g.left i) := rfl
@[simp] theorem position_last {v e : Nat} (g : EdgeList v e) (extra : Fin e → Nat) (i : Fin e) :
    position g extra i (Fin.last (extra i+1))=.inl (g.right i) := by
  change position g extra i (Fin.last (extra i)).succ=_
  simp only [position,Fin.cases_succ,Fin.lastCases_last]
@[simp] theorem position_internal {v e : Nat} (g : EdgeList v e) (extra : Fin e → Nat)
    (i : Fin e) (j : Fin (extra i)) :
    position g extra i j.castSucc.succ=.inr ⟨i,j⟩ := by simp [position]

def left {v e : Nat} (g : EdgeList v e) (extra : Fin e → Nat) (i : Edges extra) : Vertices v extra :=
  position g extra i.1 i.2.castSucc
def right {v e : Nat} (g : EdgeList v e) (extra : Fin e → Nat) (i : Edges extra) : Vertices v extra :=
  position g extra i.1 i.2.succ

def Proper {v e q : Nat} (g : EdgeList v e) (extra : Fin e → Nat) (c : Vertices v extra → Fin q) : Prop :=
  ∀ i,c (left g extra i)≠c (right g extra i)
instance {v e q : Nat} (g : EdgeList v e) (extra : Fin e → Nat) (c : Vertices v extra → Fin q) :
    Decidable (Proper g extra c) := inferInstanceAs (Decidable (∀ i,c (left g extra i)≠c (right g extra i)))
abbrev Colorings {v e : Nat} (q : Nat) (g : EdgeList v e) (extra : Fin e → Nat) :=
  {c : Vertices v extra → Fin q // Proper g extra c}

abbrev PathSequences {v e : Nat} (q : Nat) (g : EdgeList v e) (extra : Fin e → Nat) :=
  Σ c : Fin v → Fin q,∀ i : Fin e,
    PathSequenceColoring.Sequences q (extra i+1) (c (g.left i)) (c (g.right i))

def restrict {v e q : Nat} (g : EdgeList v e) (extra : Fin e → Nat) (c : Colorings q g extra) :
    PathSequences q g extra :=
  ⟨(fun v => c.val (.inl v)),fun i => ⟨(fun j => c.val (position g extra i j)),by
    refine ⟨?_,?_,?_⟩
    · simp
    · simp
    · intro j; exact c.property ⟨i,j⟩⟩⟩

def assemble {v e q : Nat} (g : EdgeList v e) (extra : Fin e → Nat) (c : PathSequences q g extra) :
    Vertices v extra → Fin q
  | .inl v => c.1 v
  | .inr ⟨i,j⟩ => (c.2 i).val j.castSucc.succ

theorem assemble_position {v e q : Nat} (g : EdgeList v e) (extra : Fin e → Nat)
    (c : PathSequences q g extra) (i : Fin e) (j : Fin (extra i+2)) :
    assemble g extra c (position g extra i j)=(c.2 i).val j := by
  refine Fin.cases ?_ (fun j => ?_) j
  · exact (c.2 i).property.1.symm
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [Fin.succ_last,position_last,assemble] using (c.2 i).property.2.1.symm
    · rw [position_internal]; rfl

def coloringSequenceEquiv {v e : Nat} (q : Nat) (g : EdgeList v e) (extra : Fin e → Nat) :
    Colorings q g extra ≃ PathSequences q g extra where
  toFun := restrict g extra
  invFun c := ⟨assemble g extra c,by
    rintro ⟨i,j⟩
    change assemble g extra c (position g extra i j.castSucc)≠assemble g extra c (position g extra i j.succ)
    rw [assemble_position,assemble_position]
    exact (c.2 i).property.2.2 j⟩
  left_inv c := by
    apply Subtype.ext
    funext x
    rcases x with v | ⟨i,j⟩
    · rfl
    · exact congrArg c.val (position_internal g extra i j)
  right_inv c := by
    apply Sigma.ext (by funext v; rfl)
    apply heq_of_eq
    funext i
    apply Subtype.ext
    funext j
    exact assemble_position g extra c i j

abbrev PathColorings {v e : Nat} (q : Nat) (g : EdgeList v e) (len : Fin e → Nat) :=
  Σ c : Fin v → Fin q,∀ i : Fin e,PathTransfer.EndpointColorings q (len i) (c (g.left i)) (c (g.right i))

def coloringPathEquiv {v e : Nat} (q : Nat) (g : EdgeList v e) (extra : Fin e → Nat) :
    Colorings q g extra ≃ PathColorings q g (fun i => extra i+1) :=
  (coloringSequenceEquiv q g extra).trans (Equiv.sigmaCongrRight (fun c =>
    Equiv.piCongrRight (fun i => PathSequenceColoring.sequenceEquiv q (extra i+1) (c (g.left i)) (c (g.right i)))))

def vertexEnumeration {v e : Nat} (extra : Fin e → Nat) :
    Vertices v extra ≃ Fin (Fintype.card (Vertices v extra)) := Fintype.equivFin _
def edgeEnumeration {e : Nat} (extra : Fin e → Nat) :
    Edges extra ≃ Fin (Fintype.card (Edges extra)) := Fintype.equivFin _

def graph {v e : Nat} (g : EdgeList v e) (extra : Fin e → Nat) :
    EdgeList (Fintype.card (Vertices v extra)) (Fintype.card (Edges extra)) where
  left i := vertexEnumeration extra (left g extra ((edgeEnumeration extra).symm i))
  right i := vertexEnumeration extra (right g extra ((edgeEnumeration extra).symm i))

def graphColoringEquiv {v e : Nat} (g : EdgeList v e) (extra : Fin e → Nat) :
    ProperColorings (graph g extra) ≃ Colorings 64 g extra where
  toFun c := ⟨fun x => c.val (vertexEnumeration extra x),by
    intro i
    simpa only [graph,Equiv.symm_apply_apply] using c.property (edgeEnumeration extra i)⟩
  invFun c := ⟨fun x => c.val ((vertexEnumeration extra).symm x),by
    intro i
    simpa only [graph,Equiv.symm_apply_apply] using c.property ((edgeEnumeration extra).symm i)⟩
  left_inv c := by apply Subtype.ext; funext x; exact congrArg c.val (Equiv.apply_symm_apply _ x)
  right_inv c := by apply Subtype.ext; funext x; exact congrArg c.val (Equiv.symm_apply_apply _ x)

theorem properCount_eq_paths {v e : Nat} (g : EdgeList v e) (extra : Fin e → Nat) :
    properColoringCount (graph g extra)=Fintype.card (PathColorings 64 g (fun i => extra i+1)) :=
  Fintype.card_congr ((graphColoringEquiv g extra).trans (coloringPathEquiv 64 g extra))

theorem vertex_count {v e : Nat} (extra : Fin e → Nat) :
    Fintype.card (Vertices v extra)=v+∑ i : Fin e,extra i := by simp [Vertices]
theorem edge_count {e : Nat} (extra : Fin e → Nat) :
    Fintype.card (Edges extra)=∑ i : Fin e,(extra i+1) := by simp [Edges]

def classedGraph {v e : Nat} (g : EdgeList v e) (classes : Fin e → Fin 7) (B j : Nat) :=
  graph g (fun i => 2*(j*B^(classes i).val)-1)

theorem classed_count {v e : Nat} (g : EdgeList v e) (classes : Fin e → Fin 7)
    (B j : Nat) (hB : 1≤B) (hj : 1≤j) :
    properColoringCount (classedGraph g classes B j)=ClassedSubdivision.count g classes B j := by
  unfold classedGraph
  rw [properCount_eq_paths]
  have h : (fun i : Fin e => 2*(j*B^(classes i).val)-1+1)=fun i => 2*(j*B^(classes i).val) := by
    funext i
    have hp : 0<B^(classes i).val := pow_pos (by omega) _
    have hm : 0<j*B^(classes i).val := Nat.mul_pos (by omega) hp
    omega
  exact Fintype.card_congr (Equiv.cast (congrArg (PathColorings 64 g) h))

#print axioms coloringSequenceEquiv
#print axioms coloringPathEquiv
#print axioms graphColoringEquiv
#print axioms properCount_eq_paths
#print axioms classed_count
end VariableSubdivision
