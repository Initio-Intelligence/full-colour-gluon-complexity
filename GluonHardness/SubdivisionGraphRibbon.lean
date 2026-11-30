import GluonHardness.SubdivisionEuler

/-! A genus-zero ribbon realization of an actual edge list, and its subdivision. -/
noncomputable section
namespace VariableSubdivision
open Color.MedialNetwork Color.RibbonEuler CombinatorialMap.EdgeInsertion CoalitionRibbonSplice
open SubdivisionInterpolation

/-- A rotation with exactly the graph's vertices and paired endpoint edges.
The Euler equation concerns the actual full dart permutations. -/
structure GraphRibbon {v e : Nat} (g : EdgeList v e) where
  rotation : Equiv.Perm (Dart e)
  label : Dart e → Fin v
  surjective : Function.Surjective label
  sameCycle : ∀ d f,rotation.SameCycle d f ↔ label d=label f
  left : ∀ i,label (i,0)=g.left i
  right : ∀ i,label (i,1)=g.right i
  euler : (vertexCycleCount rotation : Int)-e+boundaryCycleCount rotation (selected Finset.univ)=
    2*Color.RibbonEuler.componentCount rotation Finset.univ

def oldVertexMap {v e : Nat} {g : EdgeList v e} (R : GraphRibbon g) : OldVertex R.rotation → Fin v :=
  Quotient.lift R.label (fun d f h => (R.sameCycle d f).mp h)

def oldVertexEquiv {v e : Nat} {g : EdgeList v e} (R : GraphRibbon g) : OldVertex R.rotation ≃ Fin v :=
  Equiv.ofBijective (oldVertexMap R) ⟨by
    intro a b h
    induction a using Quotient.ind with
    | _ a =>
      induction b using Quotient.ind with
      | _ b => exact Quotient.sound ((R.sameCycle a b).mpr h),by
    intro v
    obtain ⟨d,hd⟩ := R.surjective v
    exact ⟨Quotient.mk _ d,hd⟩⟩

def rawGraphLabel {v e : Nat} {g : EdgeList v e} (R : GraphRibbon g) (extra : Fin e → Nat)
    (d : RawDart extra) : Vertices v extra :=
  (Equiv.sumCongr (oldVertexEquiv R) (Equiv.refl _)) (vertexLabel R.rotation extra d)

@[simp] theorem rawGraphLabel_old {v e : Nat} {g : EdgeList v e} (R : GraphRibbon g) (extra : Fin e → Nat)
    (d : Dart e) : rawGraphLabel R extra (oldDart extra d)=.inl (R.label d) := by
  unfold rawGraphLabel
  rw [vertexLabel_old]
  rfl
@[simp] theorem rawGraphLabel_new {v e : Nat} {g : EdgeList v e} (R : GraphRibbon g) (extra : Fin e → Nat)
    (d : InternalDart extra) : rawGraphLabel R extra (newDart extra d)=.inr d.1 := by
  unfold rawGraphLabel
  rw [vertexLabel_new]
  rfl

theorem rawGraphLabel_surjective {v e : Nat} {g : EdgeList v e} (R : GraphRibbon g) (extra : Fin e → Nat) :
    Function.Surjective (rawGraphLabel R extra) := by
  intro x
  rcases x with v | j
  · obtain ⟨d,hd⟩ := R.surjective v
    exact ⟨oldDart extra d,by rw [rawGraphLabel_old,hd]⟩
  · exact ⟨newDart extra (j,0),rawGraphLabel_new R extra (j,0)⟩

theorem rawGraphLabel_sameCycle {v e : Nat} {g : EdgeList v e} (R : GraphRibbon g) (extra : Fin e → Nat)
    (d f : RawDart extra) :
    (rawRotation R.rotation extra).SameCycle d f ↔ rawGraphLabel R extra d=rawGraphLabel R extra f := by
  have hc : Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (rawRotation R.rotation extra)))=
      Fintype.card (OldVertex R.rotation ⊕ (Σ i : Fin e,Fin (extra i))) := by
    change orbitCount (rawRotation R.rotation extra)=_
    rw [vertex_count_exact _ _ R.euler]
    simp only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
    rfl
  have hb := (Fintype.bijective_iff_surjective_and_card (vertexMap R.rotation extra)).mpr
    ⟨vertexMap_surjective _ _,hc⟩
  constructor
  · intro h
    exact congrArg (Equiv.sumCongr (oldVertexEquiv R) (Equiv.refl _))
      (congrArg (vertexMap R.rotation extra) (Quotient.sound h))
  · intro h
    apply @Quotient.exact _ (Equiv.Perm.SameCycle.setoid (rawRotation R.rotation extra)) d f
    apply hb.injective
    exact (Equiv.sumCongr (oldVertexEquiv R) (Equiv.refl _)).injective h

theorem rawGraphLabel_left {v e : Nat} {g : EdgeList v e} (R : GraphRibbon g) (extra : Fin e → Nat)
    (i : Edges extra) : rawGraphLabel R extra (i,0)=left g extra i := by
  rcases i with ⟨i,j⟩
  refine Fin.cases ?_ (fun j => ?_) j
  · change rawGraphLabel R extra (oldDart extra (i,0))=position g extra i 0
    rw [rawGraphLabel_old,position_zero,R.left]
  · change rawGraphLabel R extra (newDart extra (⟨i,j⟩,0))=position g extra i j.succ.castSucc
    rw [rawGraphLabel_new]
    exact (position_internal g extra i j).symm

theorem rawGraphLabel_right {v e : Nat} {g : EdgeList v e} (R : GraphRibbon g) (extra : Fin e → Nat)
    (i : Edges extra) : rawGraphLabel R extra (i,1)=right g extra i := by
  rcases i with ⟨i,j⟩
  refine Fin.lastCases ?_ (fun j => ?_) j
  · change rawGraphLabel R extra (oldDart extra (i,1))=position g extra i (Fin.last (extra i+1))
    rw [rawGraphLabel_old,position_last,R.right]
  · change rawGraphLabel R extra (newDart extra (⟨i,j⟩,1))=position g extra i j.castSucc.succ
    rw [rawGraphLabel_new,position_internal]

def graphLabel {v e : Nat} {g : EdgeList v e} (R : GraphRibbon g) (extra : Fin e → Nat)
    (d : Dart (Fintype.card (Edges extra))) : Fin (Fintype.card (Vertices v extra)) :=
  vertexEnumeration extra (rawGraphLabel R extra ((rawEnumeration extra).symm d))

def subdivideRibbon {v e : Nat} {g : EdgeList v e} (R : GraphRibbon g) (extra : Fin e → Nat) :
    GraphRibbon (graph g extra) where
  rotation := standardRotation R.rotation extra
  label := graphLabel R extra
  surjective := (vertexEnumeration extra).surjective.comp
    ((rawGraphLabel_surjective R extra).comp (rawEnumeration extra).symm.surjective)
  sameCycle d f := by
    obtain ⟨d,rfl⟩ := (rawEnumeration extra).surjective d
    obtain ⟨f,rfl⟩ := (rawEnumeration extra).surjective f
    rw [← sameCycle_transport (rawEnumeration extra) (rawRotation R.rotation extra)
      (standardRotation R.rotation extra) (enumeration_rotation R.rotation extra),rawGraphLabel_sameCycle R extra]
    simp only [graphLabel,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq]
  left i := by
    change vertexEnumeration extra (rawGraphLabel R extra ((edgeEnumeration extra).symm i,0))=_
    rw [rawGraphLabel_left]
    rfl
  right i := by
    change vertexEnumeration extra (rawGraphLabel R extra ((edgeEnumeration extra).symm i,1))=_
    rw [rawGraphLabel_right]
    rfl
  euler := genus_zero R.rotation extra R.euler

#print axioms subdivideRibbon
#print axioms rawGraphLabel_sameCycle
end VariableSubdivision
