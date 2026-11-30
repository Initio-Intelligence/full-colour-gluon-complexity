import GluonHardness.PermutationFirstReturnQuotients

noncomputable section
namespace PermutationFirstReturn
open Equiv
variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev Outside (σ : Perm α) (S : Finset α) (d : α) : Prop := ¬Active σ S (Quotient.mk _ d)

omit [Fintype α] [DecidableEq α] in
theorem outside_not_mem (σ : Perm α) (S : Finset α) (d : α) (hd : Outside σ S d) : d∉S := by
  intro hm
  exact hd ⟨⟨d,hm⟩,rfl⟩

omit [Fintype α] [DecidableEq α] in
theorem outside_sameCycle (σ : Perm α) (S : Finset α) {d f : α}
    (hd : Outside σ S d) (hs : σ.SameCycle d f) : Outside σ S f := by
  change ¬Active σ S (Quotient.mk _ f)
  rw [← Quotient.sound hs]
  exact hd

omit [Fintype α] [DecidableEq α] in
theorem outside_pow (σ : Perm α) (S : Finset α) {d : α} (hd : Outside σ S d) (n : Nat) :
    Outside σ S ((σ^n) d) := outside_sameCycle σ S hd ((Perm.SameCycle.refl _ _).pow_right)

omit [Fintype α] [DecidableEq α] in
theorem outside_power_agree (σ δ : Perm α) (S : Finset α)
    (ha : ∀ x,x∉S → σ x=δ x) {d : α} (hd : Outside σ S d) (n : Nat) :
    (δ^n) d=(σ^n) d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply,ih,pow_succ',Perm.mul_apply]
    exact (ha _ (outside_not_mem σ S _ (outside_pow σ S hd n))).symm

omit [DecidableEq α] in
theorem outside_sameCycle_agree (σ δ : Perm α) (S : Finset α)
    (ha : ∀ x,x∉S → σ x=δ x) {d f : α} (hd : Outside σ S d) :
    σ.SameCycle d f ↔ δ.SameCycle d f := by
  constructor
  · intro hs
    obtain ⟨n,hn⟩ := hs.exists_nat_pow_eq
    have hp : (δ^n) d=f := (outside_power_agree σ δ S ha hd n).trans hn
    simpa only [hp] using (Perm.SameCycle.refl δ d).pow_right (n:=n)
  · intro hs
    obtain ⟨n,hn⟩ := hs.exists_nat_pow_eq
    have hp : (σ^n) d=f := (outside_power_agree σ δ S ha hd n).symm.trans hn
    simpa only [hp] using (Perm.SameCycle.refl σ d).pow_right (n:=n)

omit [DecidableEq α] in
theorem outside_agree (σ δ : Perm α) (S : Finset α)
    (ha : ∀ x,x∉S → σ x=δ x) {d : α} (hd : Outside σ S d) : Outside δ S d := by
  intro he
  obtain ⟨x,hx⟩ := (active_mk_iff δ S d).mp he
  have hs := (outside_sameCycle_agree σ δ S ha hd).mpr hx.2.symm
  exact hd ((active_mk_iff σ S d).mpr ⟨x,hx.1,hs.symm⟩)

def inactiveMap (σ δ : Perm α) (S : Finset α) (ha : ∀ x,x∉S → σ x=δ x)
    (q : Inactive σ S) : Inactive δ S :=
  ⟨Quotient.mk _ q.val.out,outside_agree σ δ S ha (by
    change ¬Active σ S (Quotient.mk _ q.val.out)
    rw [Quotient.out_eq]
    exact q.property)⟩

omit [DecidableEq α] in
theorem inactiveMap_inverse (σ δ : Perm α) (S : Finset α) (ha : ∀ x,x∉S → σ x=δ x)
    (q : Inactive σ S) : inactiveMap δ σ S (fun x hx => (ha x hx).symm) (inactiveMap σ δ S ha q)=q := by
  apply Subtype.ext
  have hd : Outside σ S q.val.out := by
    change ¬Active σ S (Quotient.mk _ q.val.out)
    rw [Quotient.out_eq]
    exact q.property
  have he : δ.SameCycle q.val.out (inactiveMap σ δ S ha q).val.out := by
    apply Quotient.exact (s:=Perm.SameCycle.setoid δ)
    exact (Quotient.out_eq (inactiveMap σ δ S ha q).val).symm
  have hs := (outside_sameCycle_agree σ δ S ha hd).mpr he
  change Quotient.mk _ (inactiveMap σ δ S ha q).val.out=q.val
  exact (Quotient.sound hs).symm.trans (Quotient.out_eq q.val)

def inactiveEquiv (σ δ : Perm α) (S : Finset α) (ha : ∀ x,x∉S → σ x=δ x) :
    Inactive σ S ≃ Inactive δ S where
  toFun := inactiveMap σ δ S ha
  invFun := inactiveMap δ σ S (fun x hx => (ha x hx).symm)
  left_inv := inactiveMap_inverse σ δ S ha
  right_inv := inactiveMap_inverse δ σ S (fun x hx => (ha x hx).symm)

def inverseCycles (σ : Perm α) : Cycles σ.symm ≃ Cycles σ :=
  Quotient.congrRight (fun _ _ => Perm.sameCycle_inv)

omit [Fintype α] [DecidableEq α] in
theorem active_inverse (σ : Perm α) (S : Finset α) (q : Cycles σ.symm) :
    Active σ.symm S q ↔ Active σ S (inverseCycles σ q) := by
  induction q using Quotient.ind with
  | _ d =>
    change Active σ.symm S (Quotient.mk _ d) ↔ Active σ S (Quotient.mk _ d)
    simp only [active_mk_iff]
    exact exists_congr (fun x => and_congr_right (fun _ => Perm.sameCycle_inv))

def inactiveInverseEquiv (σ : Perm α) (S : Finset α) : Inactive σ.symm S ≃ Inactive σ S :=
  (inverseCycles σ).subtypeEquiv (fun q => not_congr (active_inverse σ S q))

#print axioms inactiveEquiv
#print axioms inactiveInverseEquiv
end PermutationFirstReturn
