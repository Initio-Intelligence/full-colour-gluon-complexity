import GluonHardness.ClauseRibbonCore

/-! Generic orbit-label equivalences for the explicit substitution permutations. -/
noncomputable section
namespace SourceCountingReduction.ClauseRibbon
open CombinatorialMap.EdgeInsertion

theorem sameCycle_map {A B : Type*} [Finite A] (f : Equiv.Perm A) (g : Equiv.Perm B)
    (ι : A → B) (h : ∀a,ι (f a)=g (ι a)) {a b : A} (hab : f.SameCycle a b) :
    g.SameCycle (ι a) (ι b) := by
  have hp (k : Nat) (a : A) : ι ((f^k) a)=(g^k) (ι a) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,h,ih,pow_succ',Equiv.Perm.mul_apply]
  obtain ⟨k,hk⟩ := hab.exists_nat_pow_eq
  have hh : g.SameCycle (ι a) ((g^k) (ι a)) := (Equiv.Perm.SameCycle.refl g _).pow_right
  simpa only [←hp,hk] using hh

def orbitLabelEquiv {A B : Type*} [Finite A] (f : Equiv.Perm A)
    (label : A → B) (rep : B → A)
    (hstep : ∀a,label (f a)=label a) (hrep : ∀b,label (rep b)=b)
    (hreach : ∀a,f.SameCycle (rep (label a)) a) :
    Quotient (Equiv.Perm.SameCycle.setoid f) ≃ B where
  toFun := Quotient.lift label (by
    intro x y h
    obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,hstep,ih])
  invFun b := Quotient.mk _ (rep b)
  left_inv q := by induction q using Quotient.ind with | _ a => exact Quotient.sound (hreach a)
  right_inv b := hrep b

abbrev Cycles {A : Type*} (f : Equiv.Perm A) := Quotient (Equiv.Perm.SameCycle.setoid f)
def cycleMk {A : Type*} (f : Equiv.Perm A) (a : A) : Cycles f := Quotient.mk _ a

@[simp] theorem cycleMk_step {A : Type*} (f : Equiv.Perm A) (a : A) :
    cycleMk f (f a)=cycleMk f a :=
  Quotient.sound ((Equiv.Perm.SameCycle.refl f a).apply_left)

@[simp] theorem cycleMk_inverse {A : Type*} (f : Equiv.Perm A) (a : A) :
    cycleMk f (f.symm a)=cycleMk f a := by
  have h := cycleMk_step f (f.symm a)
  simpa using h.symm

theorem cycle_out {A : Type*} (f : Equiv.Perm A) (a : A) :
    f.SameCycle (Quotient.out (cycleMk f a)) a := by
  have h : cycleMk f (Quotient.out (cycleMk f a))=cycleMk f a := Quotient.out_eq _
  exact Quotient.exact h

#print axioms sameCycle_map
#print axioms orbitLabelEquiv
end SourceCountingReduction.ClauseRibbon
