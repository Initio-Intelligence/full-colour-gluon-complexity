import GluonHardness.SubdivisionGraphRibbon
import GluonHardness.SubdivisionExactQuotients

/-! Recover the source rotation from any ribbon realization of its literal
variable subdivision. Internal vertices have exactly two incident darts;
their rotations are therefore forced, rather than assumed. -/
noncomputable section
namespace VariableSubdivision.Suppression
open Color.MedialNetwork Color.RibbonEuler SubdivisionInterpolation CoalitionRibbonSplice

variable {v e : Nat} {g : EdgeList v e} {extra : Fin e → Nat}

def sourceLabel (g : EdgeList v e) (d : Dart e) : Fin v :=
  if d.2=0 then g.left d.1 else g.right d.1

def liftedLabel (R : GraphRibbon (graph g extra)) (d : RawDart extra) : Vertices v extra :=
  (vertexEnumeration extra).symm (R.label (rawEnumeration extra d))

def liftedRotation (R : GraphRibbon (graph g extra)) : Equiv.Perm (RawDart extra) :=
  ((rawEnumeration extra).trans R.rotation).trans (rawEnumeration extra).symm

theorem lifted_commutes (R : GraphRibbon (graph g extra)) (d : RawDart extra) :
    rawEnumeration extra (liftedRotation R d)=R.rotation (rawEnumeration extra d) := by
  simp [liftedRotation]

theorem lifted_sameCycle (R : GraphRibbon (graph g extra)) (d f : RawDart extra) :
    (liftedRotation R).SameCycle d f ↔ liftedLabel R d=liftedLabel R f := by
  rw [sameCycle_transport (rawEnumeration extra) (liftedRotation R) R.rotation
    (lifted_commutes R),R.sameCycle]
  exact (vertexEnumeration extra).symm.injective.eq_iff.symm

theorem lifted_label_step (R : GraphRibbon (graph g extra)) (d : RawDart extra) :
    liftedLabel R (liftedRotation R d)=liftedLabel R d :=
  (lifted_sameCycle R _ _).mp ((Equiv.Perm.SameCycle.refl _ d).apply_left)

theorem lifted_label_left (R : GraphRibbon (graph g extra)) (i : Edges extra) :
    liftedLabel R (i,0)=left g extra i := by
  change (vertexEnumeration extra).symm (R.label (edgeEnumeration extra i,0))=_
  rw [R.left]
  simp [graph]

theorem lifted_label_right (R : GraphRibbon (graph g extra)) (i : Edges extra) :
    liftedLabel R (i,1)=right g extra i := by
  change (vertexEnumeration extra).symm (R.label (edgeEnumeration extra i,1))=_
  rw [R.right]
  simp [graph]

@[simp] theorem lifted_label_old (R : GraphRibbon (graph g extra)) (d : Dart e) :
    liftedLabel R (oldDart extra d)=.inl (sourceLabel g d) := by
  rcases d with ⟨i,s⟩
  fin_cases s
  · change liftedLabel R ((⟨i,0⟩ : Edges extra),0)=.inl (g.left i)
    exact lifted_label_left R ⟨i,0⟩
  · change liftedLabel R ((⟨i,Fin.last (extra i)⟩ : Edges extra),1)=.inl (g.right i)
    rw [lifted_label_right]
    simp [right]

@[simp] theorem lifted_label_new (R : GraphRibbon (graph g extra)) (d : InternalDart extra) :
    liftedLabel R (newDart extra d)=.inr d.1 := by
  rcases d with ⟨⟨i,j⟩,s⟩
  fin_cases s
  · change liftedLabel R ((⟨i,j.succ⟩ : Edges extra),0)=.inr ⟨i,j⟩
    rw [lifted_label_left]
    exact position_internal g extra i j
  · change liftedLabel R ((⟨i,j.castSucc⟩ : Edges extra),1)=.inr ⟨i,j⟩
    rw [lifted_label_right]
    exact position_internal g extra i j

theorem oldDart_injective : Function.Injective (oldDart extra) :=
  (dartDecomposition extra).symm.injective.comp Sum.inl_injective

theorem newDart_injective : Function.Injective (newDart extra) :=
  (dartDecomposition extra).symm.injective.comp Sum.inr_injective

theorem rotation_old_exists (R : GraphRibbon (graph g extra)) (d : Dart e) :
    ∃ f, liftedRotation R (oldDart extra d)=oldDart extra f := by
  obtain ⟨x,hx⟩ := (dartDecomposition extra).symm.surjective (liftedRotation R (oldDart extra d))
  cases x with
  | inl f => exact ⟨f,hx.symm⟩
  | inr f =>
    have h := lifted_label_step R (oldDart extra d)
    rw [←hx] at h
    simp only [show (dartDecomposition extra).symm (.inr f)=newDart extra f from rfl,
      lifted_label_new,lifted_label_old] at h
    cases h

def next (R : GraphRibbon (graph g extra)) (d : Dart e) : Dart e :=
  (rotation_old_exists R d).choose

theorem next_spec (R : GraphRibbon (graph g extra)) (d : Dart e) :
    liftedRotation R (oldDart extra d)=oldDart extra (next R d) :=
  (rotation_old_exists R d).choose_spec

theorem next_injective (R : GraphRibbon (graph g extra)) : Function.Injective (next R) := by
  intro a b h
  apply oldDart_injective
  apply (liftedRotation R).injective
  rw [next_spec,next_spec,h]

def sourceRotation (R : GraphRibbon (graph g extra)) : Equiv.Perm (Dart e) :=
  Equiv.ofBijective (next R) ⟨next_injective R,Finite.surjective_of_injective (next_injective R)⟩

theorem sourceRotation_spec (R : GraphRibbon (graph g extra)) (d : Dart e) :
    liftedRotation R (oldDart extra d)=oldDart extra (sourceRotation R d) := next_spec R d

theorem rotation_new_not_fixed (R : GraphRibbon (graph g extra)) (d : InternalDart extra) :
    liftedRotation R (newDart extra d)≠newDart extra d := by
  intro h
  have hc : (liftedRotation R).SameCycle (newDart extra d)
      (newDart extra (internalFlip extra d)) := by
    apply (lifted_sameCycle R _ _).mpr
    simp [internalFlip]
  have he := newDart_injective (hc.eq_of_left h)
  have hs := congrArg Prod.snd he
  rcases d with ⟨j,s⟩
  fin_cases s <;> simp [internalFlip] at hs

theorem rotation_new_forced (R : GraphRibbon (graph g extra)) (d : InternalDart extra) :
    liftedRotation R (newDart extra d)=newDart extra (internalFlip extra d) := by
  obtain ⟨x,hx⟩ := (dartDecomposition extra).symm.surjective (liftedRotation R (newDart extra d))
  have hl := lifted_label_step R (newDart extra d)
  cases x with
  | inl f =>
    rw [←hx] at hl
    change liftedLabel R (oldDart extra f)=liftedLabel R (newDart extra d) at hl
    simp only [lifted_label_old,lifted_label_new] at hl
    cases hl
  | inr f =>
    change newDart extra f=liftedRotation R (newDart extra d) at hx
    rw [←hx,lifted_label_new,lifted_label_new] at hl
    have hj : f.1=d.1 := Sum.inr.inj hl
    have hn := rotation_new_not_fixed R d
    rcases d with ⟨j,s⟩
    rcases f with ⟨k,t⟩
    dsimp only at hj
    subst k
    rw [←hx] at hn ⊢
    fin_cases s <;> fin_cases t <;> simp_all [internalFlip]

theorem lifted_eq_subdivision (R : GraphRibbon (graph g extra)) :
    liftedRotation R=rawRotation (sourceRotation R) extra := by
  apply Equiv.ext
  intro d
  obtain ⟨x,rfl⟩ := (dartDecomposition extra).symm.surjective d
  cases x with
  | inl d => exact (sourceRotation_spec R d).trans (rotation_old _ _ d).symm
  | inr d => exact (rotation_new_forced R d).trans (rotation_new _ _ d).symm

theorem standard_eq (R : GraphRibbon (graph g extra)) :
    standardRotation (sourceRotation R) extra=R.rotation := by
  apply Equiv.ext
  intro d
  obtain ⟨d,rfl⟩ := (rawEnumeration extra).surjective d
  rw [←enumeration_rotation,←lifted_eq_subdivision,lifted_commutes]

theorem old_sameCycle (σ : Equiv.Perm (Dart e)) (a b : Dart e) :
    (rawRotation σ extra).SameCycle (oldDart extra a) (oldDart extra b) ↔ σ.SameCycle a b := by
  constructor
  · intro h
    have hh := congrArg (vertexMap σ extra) (Quotient.sound h)
    change vertexLabel σ extra (oldDart extra a)=vertexLabel σ extra (oldDart extra b) at hh
    rw [vertexLabel_old,vertexLabel_old] at hh
    exact Quotient.exact (Sum.inl.inj hh)
  · intro h
    apply @Quotient.exact _ (Equiv.Perm.SameCycle.setoid (rawRotation σ extra))
    apply (vertexEquiv σ extra).injective
    change vertexLabel σ extra (oldDart extra a)=vertexLabel σ extra (oldDart extra b)
    rw [vertexLabel_old,vertexLabel_old]
    exact congrArg Sum.inl (Quotient.sound h)

theorem source_sameCycle (R : GraphRibbon (graph g extra)) (a b : Dart e) :
    (sourceRotation R).SameCycle a b ↔ sourceLabel g a=sourceLabel g b := by
  rw [←old_sameCycle (extra:=extra),←lifted_eq_subdivision,lifted_sameCycle,
    lifted_label_old,lifted_label_old,Sum.inl.injEq]

theorem source_surjective (R : GraphRibbon (graph g extra)) : Function.Surjective (sourceLabel g) := by
  intro z
  obtain ⟨d,hd⟩ := R.surjective (vertexEnumeration extra (.inl z))
  obtain ⟨d,rfl⟩ := (rawEnumeration extra).surjective d
  have hl : liftedLabel R d=.inl z := by
    unfold liftedLabel
    rw [hd,Equiv.symm_apply_apply]
  obtain ⟨x,rfl⟩ := (dartDecomposition extra).symm.surjective d
  cases x with
  | inl a =>
    change liftedLabel R (oldDart extra a)=.inl z at hl
    rw [lifted_label_old] at hl
    exact ⟨a,Sum.inl.inj hl⟩
  | inr a =>
    change liftedLabel R (newDart extra a)=.inl z at hl
    rw [lifted_label_new] at hl
    cases hl

/-- Suppression uses the literal subdivision endpoints and the supplied
ribbon's actual rotation. No source Euler hypothesis is required. -/
def ribbon (R : GraphRibbon (graph g extra)) : GraphRibbon g where
  rotation := sourceRotation R
  label := sourceLabel g
  surjective := source_surjective R
  sameCycle := source_sameCycle R
  left i := by simp [sourceLabel]
  right i := by simp [sourceLabel]
  euler := (genus_zero_iff (sourceRotation R) extra).mp (by rw [standard_eq]; exact R.euler)

#print axioms lifted_eq_subdivision
#print axioms source_sameCycle
#print axioms ribbon
end VariableSubdivision.Suppression
