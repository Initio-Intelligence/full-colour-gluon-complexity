import GluonHardness.CountingColorMixerGluing

/-! Finite cycle labels can be certified from invariance, surjectivity, and the
exact cycle count, avoiding an assumed endpoint quotient. -/
noncomputable section
namespace CountingColorMixerLabels
open CombinatorialMap.EdgeInsertion SourceCountingReduction.ClauseRibbon
variable {D V : Type*} [Fintype D] [DecidableEq D] [Fintype V]

def cycleLabel (σ : Equiv.Perm D) (L : D → V) (h : ∀d,L (σ d)=L d) : Cycles σ → V :=
  Quotient.lift L (by
    intro d e he
    obtain ⟨n,rfl⟩ := he.exists_nat_pow_eq
    clear he
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,h,ih])

theorem sameCycle_iff (σ : Equiv.Perm D) (L : D → V) (h : ∀d,L (σ d)=L d)
    (hs : Function.Surjective L) (hc : orbitCount σ=Fintype.card V) (d e : D) :
    σ.SameCycle d e ↔ L d=L e := by
  have hb : Function.Bijective (cycleLabel σ L h) := by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    constructor
    · intro v
      obtain ⟨d,hd⟩ := hs v
      exact ⟨cycleMk σ d,hd⟩
    · exact hc
  constructor
  · intro he
    exact congrArg (cycleLabel σ L h) (Quotient.sound he)
  · intro he
    apply @Quotient.exact _ (Equiv.Perm.SameCycle.setoid σ) d e
    exact hb.injective he

theorem swap_label (L : D → V) (a b : D) (h : L a=L b) (x : D) :
    L (Equiv.swap a b x)=L x := by
  by_cases hxa : x=a
  · subst x; simpa using h.symm
  by_cases hxb : x=b
  · subst x; simpa using h
  simp [Equiv.swap_apply_def,hxa,hxb]

theorem glued_invariant {B : Type*} [Fintype B] [DecidableEq B]
    (σ : Equiv.Perm D) (γ : Equiv.Perm B) (a b : D) (u v : B)
    (L : D ⊕ B → V)
    (hσ : ∀x,L (.inl (σ x))=L (.inl x))
    (hγ : ∀x,L (.inr (γ x))=L (.inr x))
    (hau : L (.inl a)=L (.inr u)) (hbv : L (.inl b)=L (.inr v))
    (x : D ⊕ B) : L (CountingColorMixerGluing.rotation σ γ a b u v x)=L x := by
  simp only [CountingColorMixerGluing.rotation,Equiv.Perm.mul_apply,
    swap_label L _ _ hbv,swap_label L _ _ hau]
  cases x with
  | inl x => exact hσ x
  | inr x => exact hγ x

#print axioms sameCycle_iff
end CountingColorMixerLabels
