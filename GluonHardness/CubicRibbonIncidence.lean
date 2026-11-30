import GluonHardness.CubicRegularizerRibbonIteration
import GluonHardness.CoalitionSubdivision

/-! Enumerate the three darts at each cubic vertex in the supplied ribbon's
actual cyclic order. This preserves literal edge indices and endpoints. -/
noncomputable section
namespace VariableSubdivision.CubicRibbonIncidence
open Color.MedialNetwork CoalitionRibbonSplice SubdivisionInterpolation
open scoped BigOperators
variable {N M : Nat} {g : EdgeList N M}

def fiber (R : GraphRibbon g) (v : Fin N) : Finset (Dart M) :=
  Finset.univ.filter (fun d => R.label d=v)

theorem mem_fiber (R : GraphRibbon g) (v : Fin N) (d : Dart M) :
    d∈fiber R v ↔ R.label d=v := by simp [fiber]

theorem label_step (R : GraphRibbon g) (d : Dart M) : R.label (R.rotation d)=R.label d :=
  (R.sameCycle _ _).mp ((Equiv.Perm.SameCycle.refl R.rotation d).apply_left)

theorem fiber_cycle (R : GraphRibbon g) (v : Fin N) :
    R.rotation.IsCycleOn (fiber R v : Set (Dart M)) := by
  constructor
  · exact R.rotation.bijOn (fun d => by simp only [Finset.mem_coe,mem_fiber,label_step])
  · intro a ha b hb
    exact (R.sameCycle a b).mpr (((mem_fiber R v a).mp ha).trans ((mem_fiber R v b).mp hb).symm)

def anchor (R : GraphRibbon g) (v : Fin N) : Dart M := Classical.choose (R.surjective v)

theorem anchor_label (R : GraphRibbon g) (v : Fin N) : R.label (anchor R v)=v :=
  Classical.choose_spec (R.surjective v)

def slot (R : GraphRibbon g) (p : Fin N × Fin 3) : Dart M :=
  (R.rotation^p.2.val) (anchor R p.1)

theorem slot_label (R : GraphRibbon g) (p : Fin N × Fin 3) : R.label (slot R p)=p.1 := by
  rw [←anchor_label R p.1]
  exact (R.sameCycle _ _).mp ((Equiv.Perm.SameCycle.refl R.rotation (anchor R p.1)).pow_left)

theorem slot_injective (R : GraphRibbon g) (hdegree : ∀v,(fiber R v).card=3) :
    Function.Injective (slot R) := by
  rintro ⟨v,i⟩ ⟨w,j⟩ he
  have hv := congrArg R.label he
  simp only [slot_label] at hv
  subst w
  apply Prod.ext
  · rfl
  apply Fin.ext
  exact (fiber_cycle R v).injOn_pow_apply ((mem_fiber R v _).mpr (anchor_label R v))
    (by change i.val<(fiber R v).card; rw [hdegree]; exact i.isLt)
    (by change j.val<(fiber R v).card; rw [hdegree]; exact j.isLt) he

theorem slot_surjective (R : GraphRibbon g) (hdegree : ∀v,(fiber R v).card=3) :
    Function.Surjective (slot R) := by
  intro d
  obtain ⟨k,hk,he⟩ := (fiber_cycle R (R.label d)).exists_pow_eq
    ((mem_fiber R _ _).mpr (anchor_label R _)) ((mem_fiber R _ _).mpr rfl)
  rw [hdegree] at hk
  exact ⟨(R.label d,⟨k,hk⟩),he⟩

def incidence (R : GraphRibbon g) (hdegree : ∀v,(fiber R v).card=3) : Incidence N M :=
  (Equiv.ofBijective (slot R) ⟨slot_injective R hdegree,slot_surjective R hdegree⟩).symm

theorem incidence_vertex (R : GraphRibbon g) (hdegree : ∀v,(fiber R v).card=3) (d : Dart M) :
    (incidence R hdegree d).1=R.label d := by
  have h := slot_label R (incidence R hdegree d)
  have he : slot R (incidence R hdegree d)=d := (incidence R hdegree).symm_apply_apply d
  rw [he] at h
  exact h.symm

theorem slot_next (R : GraphRibbon g) (hdegree : ∀v,(fiber R v).card=3) (p : Fin N × Fin 3) :
    slot R (shift N p)=R.rotation (slot R p) := by
  have h := (fiber_cycle R p.1).pow_card_apply ((mem_fiber R _ _).mpr (anchor_label R _))
  rw [hdegree] at h
  rcases p with ⟨v,j⟩
  fin_cases j <;> simp [slot,shift,portNext,pow_succ,Equiv.Perm.mul_apply] at *
  exact h.symm

theorem rotation_eq (R : GraphRibbon g) (hdegree : ∀v,(fiber R v).card=3) :
    sourceRotation (incidence R hdegree)=R.rotation := by
  apply Equiv.ext
  intro d
  change slot R (shift N (incidence R hdegree d))=R.rotation d
  rw [slot_next R hdegree]
  exact congrArg R.rotation ((incidence R hdegree).symm_apply_apply d)

theorem incidence_left (R : GraphRibbon g) (hdegree : ∀v,(fiber R v).card=3) (i : Fin M) :
    (incidence R hdegree (i,0)).1=g.left i := by rw [incidence_vertex,R.left]

theorem incidence_right (R : GraphRibbon g) (hdegree : ∀v,(fiber R v).card=3) (i : Fin M) :
    (incidence R hdegree (i,1)).1=g.right i := by rw [incidence_vertex,R.right]

theorem genus_zero (R : GraphRibbon g) (hdegree : ∀v,(fiber R v).card=3) :
    CoalitionSubdivision.SourceGenusZero (incidence R hdegree) := by
  unfold CoalitionSubdivision.SourceGenusZero
  rw [rotation_eq]
  exact R.euler

#print axioms incidence
#print axioms rotation_eq
#print axioms genus_zero
end VariableSubdivision.CubicRibbonIncidence
