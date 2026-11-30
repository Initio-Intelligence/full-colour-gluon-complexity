import GluonHardness.CubicRibbonIncidence

/-! The same cyclic enumeration with a specified, potentially computed anchor. -/
noncomputable section
namespace VariableSubdivision.CubicRibbonIncidence
open Color.MedialNetwork CoalitionRibbonSplice SubdivisionInterpolation
variable {N M : Nat} {g : EdgeList N M}

def anchoredSlot (R : GraphRibbon g) (a : Fin N → Dart M) (p : Fin N × Fin 3) : Dart M :=
  (R.rotation^p.2.val) (a p.1)

theorem anchoredSlot_label (R : GraphRibbon g) (a : Fin N → Dart M)
    (ha : ∀v,R.label (a v)=v) (p : Fin N × Fin 3) : R.label (anchoredSlot R a p)=p.1 := by
  rw [←ha p.1]
  exact (R.sameCycle _ _).mp ((Equiv.Perm.SameCycle.refl R.rotation (a p.1)).pow_left)

theorem anchoredSlot_injective (R : GraphRibbon g) (a : Fin N → Dart M)
    (ha : ∀v,R.label (a v)=v) (hdegree : ∀v,(fiber R v).card=3) :
    Function.Injective (anchoredSlot R a) := by
  rintro ⟨v,i⟩ ⟨w,j⟩ he
  have hv := congrArg R.label he
  simp only [anchoredSlot_label R a ha] at hv
  subst w
  apply Prod.ext
  · rfl
  apply Fin.ext
  exact (fiber_cycle R v).injOn_pow_apply ((mem_fiber R v _).mpr (ha v))
    (by change i.val<(fiber R v).card; rw [hdegree]; exact i.isLt)
    (by change j.val<(fiber R v).card; rw [hdegree]; exact j.isLt) he

theorem anchoredSlot_surjective (R : GraphRibbon g) (a : Fin N → Dart M)
    (ha : ∀v,R.label (a v)=v) (hdegree : ∀v,(fiber R v).card=3) :
    Function.Surjective (anchoredSlot R a) := by
  intro d
  obtain ⟨k,hk,he⟩ := (fiber_cycle R (R.label d)).exists_pow_eq
    ((mem_fiber R _ _).mpr (ha _)) ((mem_fiber R _ _).mpr rfl)
  rw [hdegree] at hk
  exact ⟨(R.label d,⟨k,hk⟩),he⟩

def anchoredIncidence (R : GraphRibbon g) (a : Fin N → Dart M)
    (ha : ∀v,R.label (a v)=v) (hdegree : ∀v,(fiber R v).card=3) : Incidence N M :=
  (Equiv.ofBijective (anchoredSlot R a)
    ⟨anchoredSlot_injective R a ha hdegree,anchoredSlot_surjective R a ha hdegree⟩).symm

theorem anchoredIncidence_vertex (R : GraphRibbon g) (a : Fin N → Dart M)
    (ha : ∀v,R.label (a v)=v) (hdegree : ∀v,(fiber R v).card=3) (d : Dart M) :
    (anchoredIncidence R a ha hdegree d).1=R.label d := by
  have h := anchoredSlot_label R a ha (anchoredIncidence R a ha hdegree d)
  have he : anchoredSlot R a (anchoredIncidence R a ha hdegree d)=d :=
    (anchoredIncidence R a ha hdegree).symm_apply_apply d
  rw [he] at h
  exact h.symm

theorem anchoredSlot_next (R : GraphRibbon g) (a : Fin N → Dart M)
    (ha : ∀v,R.label (a v)=v) (hdegree : ∀v,(fiber R v).card=3) (p : Fin N × Fin 3) :
    anchoredSlot R a (shift N p)=R.rotation (anchoredSlot R a p) := by
  have h := (fiber_cycle R p.1).pow_card_apply ((mem_fiber R _ _).mpr (ha _))
  rw [hdegree] at h
  rcases p with ⟨v,j⟩
  fin_cases j <;> simp [anchoredSlot,shift,portNext,pow_succ,Equiv.Perm.mul_apply] at *
  exact h.symm

theorem anchored_rotation_eq (R : GraphRibbon g) (a : Fin N → Dart M)
    (ha : ∀v,R.label (a v)=v) (hdegree : ∀v,(fiber R v).card=3) :
    sourceRotation (anchoredIncidence R a ha hdegree)=R.rotation := by
  apply Equiv.ext
  intro d
  change anchoredSlot R a (shift N (anchoredIncidence R a ha hdegree d))=R.rotation d
  rw [anchoredSlot_next R a ha hdegree]
  exact congrArg R.rotation ((anchoredIncidence R a ha hdegree).symm_apply_apply d)

theorem anchored_genus_zero (R : GraphRibbon g) (a : Fin N → Dart M)
    (ha : ∀v,R.label (a v)=v) (hdegree : ∀v,(fiber R v).card=3) :
    CoalitionSubdivision.SourceGenusZero (anchoredIncidence R a ha hdegree) := by
  unfold CoalitionSubdivision.SourceGenusZero
  rw [anchored_rotation_eq]
  exact R.euler
end VariableSubdivision.CubicRibbonIncidence
