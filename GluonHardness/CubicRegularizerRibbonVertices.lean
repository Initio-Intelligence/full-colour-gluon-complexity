import GluonHardness.CubicRegularizerRibbonComponents

/-! Exact vertex labels of a single attachment: all source vertices plus the
five new gadget vertices. The attachment terminal is identified with the chosen
source corner, and no other vertex identifications occur. -/
noncomputable section
namespace SourceCountingReduction.CubicRegularizerRibbon
open CoalitionRibbonSplice CombinatorialMap.EdgeInsertion ClauseRibbon
open Color.MedialNetwork Color.RibbonEuler VariableSubdivision SubdivisionInterpolation
variable {n m : Nat} {g : EdgeList n m}

def tileLabel (v : Fin n) (i : Fin 6) : Fin n ⊕ Fin 5 :=
  if h : i=5 then .inl v else .inr ⟨i.val,by have := i.isLt; have : i.val≠5 := fun he => h (Fin.ext he); omega⟩

def rawLabel (R : GraphRibbon g) (a : Dart m) : WedgeDart (Dart m) → Fin n ⊕ Fin 5 :=
  Sum.elim (fun d => .inl (R.label d)) (fun d => tileLabel (R.label a) (Tile.vertexLabel d))

theorem rawLabel_rotation (R : GraphRibbon g) (a : Dart m) (d : WedgeDart (Dart m)) :
    rawLabel R a (rotation R.rotation a d)=rawLabel R a d := by
  rcases d with d|d
  · have hl : R.label (R.rotation d)=R.label d :=
      ((R.sameCycle d (R.rotation d)).mp (Equiv.Perm.SameCycle.refl R.rotation d).apply_right).symm
    rw [rotation_inl]
    by_cases hd : R.rotation d=a
    · simp only [hd,ite_true,rawLabel,Sum.elim_inr,Sum.elim_inl,tileLabel,Tile.terminal_label,dif_pos rfl]
      exact congrArg Sum.inl (hd ▸ hl)
    · simpa only [hd,ite_false,rawLabel,Sum.elim_inl] using congrArg Sum.inl hl
  · rw [rotation_inr]
    by_cases hd : d=Tile.terminal
    · subst d
      simp [rawLabel,tileLabel,Tile.terminal_label]
    · have hl : Tile.vertexLabel (Tile.rotation d)=Tile.vertexLabel d :=
        ((Tile.vertex_sameCycle d (Tile.rotation d)).mp
          (Equiv.Perm.SameCycle.refl Tile.rotation d).apply_right).symm
      simp only [hd,ite_false,rawLabel,Sum.elim_inr,hl]

theorem rawLabel_surjective (R : GraphRibbon g) (a : Dart m) : Function.Surjective (rawLabel R a) := by
  rintro (v|v)
  · obtain ⟨d,hd⟩ := R.surjective v
    exact ⟨.inl d,congrArg Sum.inl hd⟩
  · refine ⟨.inr (Tile.vertexRep v.castSucc),?_⟩
    change tileLabel (R.label a) (Tile.vertexLabel (Tile.vertexRep v.castSucc))=Sum.inr v
    rw [Tile.vertex_rep_label]
    have hn : v.castSucc≠(5 : Fin 6) := by
      intro h
      have he : v.val=5 := congrArg Fin.val h
      have hv := v.isLt
      omega
    rw [tileLabel,dif_neg hn]
    rfl

def rawVertexMap (R : GraphRibbon g) (a : Dart m) : Cycles (rotation R.rotation a) → Fin n ⊕ Fin 5 :=
  Quotient.lift (rawLabel R a) (by
    intro d e h
    obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,rawLabel_rotation,ih])

theorem rawVertexMap_surjective (R : GraphRibbon g) (a : Dart m) :
    Function.Surjective (rawVertexMap R a) := by
  intro v
  obtain ⟨d,hd⟩ := rawLabel_surjective R a v
  exact ⟨cycleMk (rotation R.rotation a) d,hd⟩

theorem source_vertex_count (R : GraphRibbon g) : orbitCount R.rotation=n := by
  have h := Fintype.card_congr (oldVertexEquiv R)
  simpa only [Fintype.card_fin,orbitCount,OldVertex] using h

theorem rawVertexMap_bijective (R : GraphRibbon g) (a : Dart m) :
    Function.Bijective (rawVertexMap R a) := by
  apply (Fintype.bijective_iff_surjective_and_card (rawVertexMap R a)).mpr
  refine ⟨rawVertexMap_surjective R a,?_⟩
  change orbitCount (rotation R.rotation a)=Fintype.card (Fin n ⊕ Fin 5)
  rw [vertex_count,source_vertex_count]
  simp

theorem rawLabel_sameCycle (R : GraphRibbon g) (a : Dart m) (d e : WedgeDart (Dart m)) :
    (rotation R.rotation a).SameCycle d e ↔ rawLabel R a d=rawLabel R a e := by
  constructor
  · intro h
    exact congrArg (rawVertexMap R a) (Quotient.sound h)
  · intro h
    apply @Quotient.exact _ (Equiv.Perm.SameCycle.setoid (rotation R.rotation a)) d e
    exact (rawVertexMap_bijective R a).injective h

#print axioms rawLabel_sameCycle
#print axioms rawLabel_surjective
end SourceCountingReduction.CubicRegularizerRibbon
