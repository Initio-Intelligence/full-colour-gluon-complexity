import GluonHardness.RealDirectionGeneric

/-! Actual Legal real-slice coordinates discharge the simultaneous-soft generic channel premises. -/
noncomputable section
namespace Color.RealSliceGeneric
open PolynomialCurrentPath RealDirectionGeneric RealSliceCurrent SeedAngularCurrent

 theorem legal_coordinate_injective {h n : ℕ} (Z W : Coordinates h) (u : ℂ)
    (hl : Legal Z W n u) (hh : Function.Injective (fun a : Fin h => (Z (.inl a)).eval u)) :
    Function.Injective (fun a : Fin (h+n) => (Z (earlierLabel a)).eval u) := by
  have hard_soft (a : Fin h) (b : Fin n) : (Z (.inr b.val)).eval u ≠ (Z (.inl a)).eval u := by
    have he := (hl b (finSumFinEquiv (.inl a))).1
    simpa only [difference, earlierLabel, Equiv.symm_apply_apply, Sum.map_inl,
      Sum.map_inr, id_eq, Polynomial.eval_sub, sub_ne_zero] using he
  have soft_soft (a b : Fin n) (hab : a.val < b.val) :
      (Z (.inr b.val)).eval u ≠ (Z (.inr a.val)).eval u := by
    have he := (hl b (finSumFinEquiv (.inr (⟨a.val,hab⟩ : Fin b.val)))).1
    simpa only [difference, earlierLabel, Equiv.symm_apply_apply, Sum.map_inl,
      Sum.map_inr, id_eq, Polynomial.eval_sub, sub_ne_zero] using he
  have hinj : Function.Injective (fun a : Fin h ⊕ Fin n =>
      (Z (a.map id Fin.val)).eval u) := by
    intro a b he
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (hh he)
      | inr b => exact (hard_soft a b he.symm).elim
    | inr a =>
      cases b with
      | inl b => exact (hard_soft b a he).elim
      | inr b =>
        rcases lt_trichotomy a.val b.val with hab | hab | hab
        · exact (soft_soft a b hab he.symm).elim
        · exact congrArg Sum.inr (Fin.ext hab)
        · exact (soft_soft b a hab he).elim
  exact hinj.comp finSumFinEquiv.symm.injective

def coordinates (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (u s : ℂ) (n : ℕ)
    (a : Fin (4+n)) : ℂ :=
  (Zpath hardZ hardW parentZ parentW u (earlierLabel a)).eval s

theorem coordinates_hard (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (u s : ℂ) (n : ℕ)
    (a : Fin 4) : coordinates parentZ parentW u s n (hardLabel n a) = hardZ a := by
  simp only [coordinates,hardLabel,earlierLabel,Equiv.symm_apply_apply,Sum.map_inl,id_eq]
  rw [(seed_hard_constant parentZ parentW u a).1,Polynomial.eval_C]

theorem coordinates_direction (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k)
    (u : ℂ) (s : ℝ) (n : ℕ) (a : Fin (4+n)) :
    SoftVertexLemma.complexify (realDirection (coordinates parentZ parentW u s n a)) =
      SoftCurrentKernel.direction
        ((Zpath hardZ hardW parentZ parentW u (earlierLabel a)).eval (s : ℂ))
        ((Wpath hardZ hardW parentZ parentW u (earlierLabel a)).eval (s : ℂ)) := by
  rw [realDirection_complexify, path_real_slice]
  rfl

theorem coordinates_injective (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (u s : ℂ) (n : ℕ)
    (hl : Legal (Zpath hardZ hardW parentZ parentW u)
      (Wpath hardZ hardW parentZ parentW u) n s) :
    Function.Injective (coordinates parentZ parentW u s n) := by
  apply legal_coordinate_injective _ _ _ hl
  intro a b he
  simp only [(seed_hard_constant parentZ parentW u a).1,
    (seed_hard_constant parentZ parentW u b).1,Polynomial.eval_C] at he
  exact hardZ_injective he

theorem genericChannels (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (u s : ℂ) (n : ℕ)
    (hl : Legal (Zpath hardZ hardW parentZ parentW u)
      (Wpath hardZ hardW parentZ parentW u) n s) :
    TreeChannelClassification.GenericChannels
      (MultiSoftRecoil.fullMomenta (fun j => realDirection
        (coordinates parentZ parentW u s n (softLabel n j))) 0)
      (fun i => realDirection (coordinates parentZ parentW u s n i)) (hardSet n) :=
  RealDirectionGeneric.genericChannels n _ (coordinates_injective parentZ parentW u s n hl)
    (coordinates_hard parentZ parentW u s n)

#print axioms legal_coordinate_injective
#print axioms genericChannels
end Color.RealSliceGeneric
