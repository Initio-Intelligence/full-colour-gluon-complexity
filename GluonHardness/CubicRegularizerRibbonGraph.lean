import GluonHardness.CubicRegularizerRibbonVertices

/-! A standard numbered GraphRibbon for one actual regularizer attachment.
The old edges come first, followed by the seven gadget edges and its bridge. -/
noncomputable section
namespace SourceCountingReduction.CubicRegularizerRibbon
open CoalitionRibbonSplice CombinatorialMap.EdgeInsertion
open Color.MedialNetwork Color.RibbonEuler VariableSubdivision SubdivisionInterpolation
variable {n m : Nat} {g : EdgeList n m}

def dartEnumeration (m : Nat) : WedgeDart (Dart m) ≃ Dart (m+8) :=
  (Equiv.sumProdDistrib (Fin m) (Fin 8) (Fin 2)).symm.trans
    (Equiv.prodCongr finSumFinEquiv (Equiv.refl _))

theorem dartEnumeration_old (d : Dart m) :
    dartEnumeration m (.inl d)=(Fin.castAdd 8 d.1,d.2) := rfl
theorem dartEnumeration_new (d : Dart 8) :
    dartEnumeration m (.inr d)=(Fin.natAdd m d.1,d.2) := rfl
theorem dartEnumeration_symm_old (d : Dart m) :
    (dartEnumeration m).symm (Fin.castAdd 8 d.1,d.2)=.inl d := by
  rw [←dartEnumeration_old,Equiv.symm_apply_apply]
theorem dartEnumeration_symm_new (d : Dart 8) :
    (dartEnumeration m).symm (Fin.natAdd m d.1,d.2)=.inr d := by
  rw [←dartEnumeration_new,Equiv.symm_apply_apply]

def standardRotation (R : GraphRibbon g) (a : Dart m) : Equiv.Perm (Dart (m+8)) :=
  ((dartEnumeration m).symm.trans (rotation R.rotation a)).trans (dartEnumeration m)

theorem dartEnumeration_rotation (R : GraphRibbon g) (a : Dart m) (d : WedgeDart (Dart m)) :
    dartEnumeration m (rotation R.rotation a d)=standardRotation R a (dartEnumeration m d) := by
  simp [standardRotation]

theorem dartEnumeration_flip (d : WedgeDart (Dart m)) :
    dartEnumeration m (edgeFlip (edgeSwitch (fun _ => true)) d)=
      edgeSwitch (fun _ => true) (dartEnumeration m d) := by
  rcases d with ⟨e,s⟩|⟨e,s⟩ <;> fin_cases s <;> rfl

theorem dartEnumeration_boundary (R : GraphRibbon g) (a : Dart m) (d : WedgeDart (Dart m)) :
    dartEnumeration m (boundary R.rotation (edgeSwitch (fun _ => true)) a d)=
      boundaryPermutation (standardRotation R a) (selected Finset.univ) (dartEnumeration m d) := by
  change dartEnumeration m ((rotation R.rotation a).symm (edgeFlip (edgeSwitch (fun _ => true)) d))=
    dartEnumeration m ((rotation R.rotation a).symm ((dartEnumeration m).symm
      (edgeSwitch (selected Finset.univ) (dartEnumeration m d))))
  rw [edgeSwitch_full,←dartEnumeration_flip,Equiv.symm_apply_apply]

def label (R : GraphRibbon g) (a : Dart m) (d : Dart (m+8)) : Fin (n+5) :=
  finSumFinEquiv (rawLabel R a ((dartEnumeration m).symm d))

def graph (R : GraphRibbon g) (a : Dart m) : EdgeList (n+5) (m+8) where
  left i := label R a (i,0)
  right i := label R a (i,1)

theorem label_surjective (R : GraphRibbon g) (a : Dart m) : Function.Surjective (label R a) := by
  intro v
  obtain ⟨d,hd⟩ := rawLabel_surjective R a (finSumFinEquiv.symm v)
  refine ⟨dartEnumeration m d,?_⟩
  simp only [label,Equiv.symm_apply_apply,hd,Equiv.apply_symm_apply]

theorem label_sameCycle (R : GraphRibbon g) (a : Dart m) (d e : Dart (m+8)) :
    (standardRotation R a).SameCycle d e ↔ label R a d=label R a e := by
  obtain ⟨d,rfl⟩ := (dartEnumeration m).surjective d
  obtain ⟨e,rfl⟩ := (dartEnumeration m).surjective e
  rw [←sameCycle_transport (dartEnumeration m) (rotation R.rotation a) (standardRotation R a)
    (dartEnumeration_rotation R a),rawLabel_sameCycle]
  simp only [label,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq]

theorem standard_genus_zero (R : GraphRibbon g) (a : Dart m) :
    (vertexCycleCount (standardRotation R a) : Int)-(m+8)+
      boundaryCycleCount (standardRotation R a) (selected Finset.univ)=
        2*Color.RibbonEuler.componentCount (standardRotation R a) Finset.univ := by
  have hv := Fintype.card_congr (cycleTransport (dartEnumeration m)
    (rotation R.rotation a) (standardRotation R a) (dartEnumeration_rotation R a))
  have hf := Fintype.card_congr (cycleTransport (dartEnumeration m)
    (boundary R.rotation (edgeSwitch (fun _ => true)) a)
    (boundaryPermutation (standardRotation R a) (selected Finset.univ)) (dartEnumeration_boundary R a))
  have hc := Fintype.card_congr ((pairTransport (dartEnumeration m)
    (rotation R.rotation a) (edgeFlip (edgeSwitch (fun _ => true)))
    (standardRotation R a) (edgeSwitch (fun _ => true))
    (dartEnumeration_rotation R a) dartEnumeration_flip).trans (standardComponents (standardRotation R a)))
  have ho := Fintype.card_congr (standardComponents R.rotation)
  have hs : (orbitCount R.rotation : Int)-m+
      orbitCount ((edgeSwitch (fun _ => true)).trans R.rotation.symm)=
        2*Fintype.card (PairComponents R.rotation (edgeSwitch (fun _ => true))) := by
    rw [ho]
    have h := R.euler
    change (orbitCount R.rotation : Int)-m+
      orbitCount ((edgeSwitch (selected Finset.univ)).trans R.rotation.symm)=_ at h
    rwa [edgeSwitch_full] at h
  change orbitCount (rotation R.rotation a)=vertexCycleCount (standardRotation R a) at hv
  change orbitCount (boundary R.rotation (edgeSwitch (fun _ => true)) a)=
    boundaryCycleCount (standardRotation R a) (selected Finset.univ) at hf
  change Fintype.card (PairComponents (rotation R.rotation a) (edgeFlip (edgeSwitch (fun _ => true))))=
    Color.RibbonEuler.componentCount (standardRotation R a) Finset.univ at hc
  rw [←hv,←hf,←hc]
  exact genus_zero R.rotation (edgeSwitch (fun _ => true)) a m hs

def ribbon (R : GraphRibbon g) (a : Dart m) : GraphRibbon (graph R a) where
  rotation := standardRotation R a
  label := label R a
  surjective := label_surjective R a
  sameCycle := label_sameCycle R a
  left _ := rfl
  right _ := rfl
  euler := standard_genus_zero R a

theorem graph_old_left (R : GraphRibbon g) (a : Dart m) (i : Fin m) :
    (graph R a).left (Fin.castAdd 8 i)=Fin.castAdd 5 (g.left i) := by
  change finSumFinEquiv (rawLabel R a ((dartEnumeration m).symm (Fin.castAdd 8 i,0)))=_
  rw [dartEnumeration_symm_old (i,0)]
  change finSumFinEquiv (Sum.inl (R.label (i,0)))=_
  rw [R.left]
  rfl

theorem graph_old_right (R : GraphRibbon g) (a : Dart m) (i : Fin m) :
    (graph R a).right (Fin.castAdd 8 i)=Fin.castAdd 5 (g.right i) := by
  change finSumFinEquiv (rawLabel R a ((dartEnumeration m).symm (Fin.castAdd 8 i,1)))=_
  rw [dartEnumeration_symm_old (i,1)]
  change finSumFinEquiv (Sum.inl (R.label (i,1)))=_
  rw [R.right]
  rfl

theorem graph_new_left (R : GraphRibbon g) (a : Dart m) (i : Fin 8) :
    (graph R a).left (Fin.natAdd m i)=finSumFinEquiv (tileLabel (R.label a) (Tile.graph.left i)) := by
  change finSumFinEquiv (rawLabel R a ((dartEnumeration m).symm (Fin.natAdd m i,0)))=_
  rw [dartEnumeration_symm_new (m := m) (i,0)]
  change finSumFinEquiv (tileLabel (R.label a) (Tile.vertexLabel (i,0)))=_
  have h : Tile.vertexLabel (i,0)=Tile.graph.left i := Tile.ribbon.left i
  rw [h]

theorem graph_new_right (R : GraphRibbon g) (a : Dart m) (i : Fin 8) :
    (graph R a).right (Fin.natAdd m i)=finSumFinEquiv (tileLabel (R.label a) (Tile.graph.right i)) := by
  change finSumFinEquiv (rawLabel R a ((dartEnumeration m).symm (Fin.natAdd m i,1)))=_
  rw [dartEnumeration_symm_new (m := m) (i,1)]
  change finSumFinEquiv (tileLabel (R.label a) (Tile.vertexLabel (i,1)))=_
  have h : Tile.vertexLabel (i,1)=Tile.graph.right i := Tile.ribbon.right i
  rw [h]

#print axioms ribbon
#print axioms graph_old_left
#print axioms graph_old_right
#print axioms graph_new_left
#print axioms graph_new_right
end SourceCountingReduction.CubicRegularizerRibbon
