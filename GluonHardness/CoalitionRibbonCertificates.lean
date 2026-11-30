import GluonHardness.RibbonEuler

/-! Checkable finite certificates for actual ribbon permutation quotients. -/
noncomputable section
namespace CoalitionRibbonCertificates
open Color.MedialNetwork Color.RibbonEuler CombinatorialMap.EdgeInsertion

/-- A permutation specified by explicit mutually inverse dart-index tables. -/
def tablePermutation {m : Nat} (next prev : Fin (m*2) → Fin (m*2))
    (hl : ∀ i,prev (next i)=i) (hr : ∀ i,next (prev i)=i) : Equiv.Perm (Dart m) :=
  ((finProdFinEquiv : Dart m ≃ Fin (m*2)).trans {
    toFun := next
    invFun := prev
    left_inv := hl
    right_inv := hr }).trans finProdFinEquiv.symm

theorem label_pow {D : Type*} (σ : Equiv.Perm D) {n : Nat} (label : D → Fin n)
    (hs : ∀ d,label (σ d)=label d) (k : Nat) (d : D) : label ((σ^k) d)=label d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,hs,ih]

def cycleEquiv {D : Type*} [Fintype D] (σ : Equiv.Perm D) {n : Nat}
    (label : D → Fin n) (rep : Fin n → D) (distance : D → Nat)
    (hr : ∀ i,label (rep i)=i) (hs : ∀ d,label (σ d)=label d)
    (hreach : ∀ d,(σ^(distance d)) (rep (label d))=d) :
    Quotient (Equiv.Perm.SameCycle.setoid σ) ≃ Fin n where
  toFun := Quotient.lift label (by
    intro x y h
    obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
    exact (label_pow σ label hs k x).symm)
  invFun i := Quotient.mk _ (rep i)
  left_inv q := by
    induction q using Quotient.ind with
    | _ d =>
      apply Quotient.sound
      change σ.SameCycle (rep (label d)) d
      have h : σ.SameCycle (rep (label d)) ((σ^(distance d)) (rep (label d))) :=
        (Equiv.Perm.SameCycle.refl σ (rep (label d))).pow_right
      simpa only [hreach d] using h
  right_inv i := hr i

theorem sameCycle_iff_label {D : Type*} [Fintype D] (σ : Equiv.Perm D) {n : Nat}
    (label : D → Fin n) (rep : Fin n → D) (distance : D → Nat)
    (hr : ∀ i,label (rep i)=i) (hs : ∀ d,label (σ d)=label d)
    (hreach : ∀ d,(σ^(distance d)) (rep (label d))=d) (x y : D) :
    σ.SameCycle x y ↔ label x=label y := by
  let e := cycleEquiv σ label rep distance hr hs hreach
  constructor
  · intro h
    exact congrArg e (Quotient.sound h)
  · intro h
    exact Quotient.exact (e.injective h)

theorem orbit_count {D : Type*} [Fintype D] (σ : Equiv.Perm D) {n : Nat}
    (label : D → Fin n) (rep : Fin n → D) (distance : D → Nat)
    (hr : ∀ i,label (rep i)=i) (hs : ∀ d,label (σ d)=label d)
    (hreach : ∀ d,(σ^(distance d)) (rep (label d))=d) : orbitCount σ=n := by
  simpa [orbitCount] using Fintype.card_congr (cycleEquiv σ label rep distance hr hs hreach)

/-- Local steps in the actual rotation/edge connectivity relation. -/
def ConnectedStep {m : Nat} (σ : Equiv.Perm (Dart m)) (d e : Dart m) : Prop :=
  e=d ∨ e=σ d ∨ e=σ.symm d ∨ e=edgeSwitch (selected Finset.univ) d

instance {m : Nat} (σ : Equiv.Perm (Dart m)) (d e : Dart m) : Decidable (ConnectedStep σ d e) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

theorem connected_step {m : Nat} (σ : Equiv.Perm (Dart m)) (d e : Dart m)
    (h : ConnectedStep σ d e) : componentMk σ Finset.univ d=componentMk σ Finset.univ e := by
  rcases h with rfl | rfl | rfl | rfl
  · rfl
  · exact component_rotation σ Finset.univ d
  · simpa using (component_rotation σ Finset.univ (σ.symm d)).symm
  · exact component_edgeSwitch σ Finset.univ d

theorem component_count_one {m : Nat} (σ : Equiv.Perm (Dart m)) (root : Dart m)
    (parent : Dart m → Dart m) (distance : Dart m → Nat)
    (hstep : ∀ d,ConnectedStep σ d (parent d))
    (hreach : ∀ d,parent^[distance d] d=root) : componentCount σ Finset.univ=1 := by
  have hi : ∀ k d,componentMk σ Finset.univ d=componentMk σ Finset.univ (parent^[k] d) := by
    intro k
    induction k with
    | zero => intro d; rfl
    | succ k ih =>
      intro d
      rw [Function.iterate_succ_apply]
      exact (connected_step σ d (parent d) (hstep d)).trans (ih (parent d))
  have hh : ∀ d,componentMk σ Finset.univ d=componentMk σ Finset.univ root := by
    intro d
    simpa only [hreach d] using hi (distance d) d
  let e : Components σ Finset.univ ≃ Unit := {
    toFun := fun _ => ()
    invFun := fun _ => componentMk σ Finset.univ root
    left_inv := by intro q; induction q using Quot.ind with | mk d => exact (hh d).symm
    right_inv := by intro u; cases u; rfl }
  simpa [componentCount] using Fintype.card_congr e

#print axioms orbit_count
#print axioms component_count_one
end CoalitionRibbonCertificates
