import GluonHardness.CountingColorMixerGluing

/-! Oppositely oriented boundary edges leave a two-dart lens and join the
remainder of the two boundary faces. -/
namespace CountingColorMixerFaces
open Equiv.Perm CombinatorialMap.EdgeInsertion
open SourceCountingReduction.CubicRegularizerRibbon
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def splice (f : Equiv.Perm A) (g : Equiv.Perm B) (d : A) (e : B) : Equiv.Perm (A ⊕ B) :=
  Equiv.swap (Sum.inl d) (Sum.inr (g e)) *
    (Equiv.swap (Sum.inl (f d)) (Sum.inr e) * Equiv.sumCongr f g)

theorem lens_left (f : Equiv.Perm A) (g : Equiv.Perm B) (d : A) (e : B)
    (hf : f d ≠ d) (hg : g e ≠ e) : splice f g d e (Sum.inl d)=Sum.inr e := by
  simp [splice,Equiv.Perm.mul_apply,Equiv.swap_apply_def,hf,hg,Ne.symm hg]

theorem lens_right (f : Equiv.Perm A) (g : Equiv.Perm B) (d : A) (e : B)
    (hf : f d ≠ d) (hg : g e ≠ e) : splice f g d e (Sum.inr e)=Sum.inl d := by
  simp [splice,Equiv.Perm.mul_apply,Equiv.swap_apply_def,hf,hg]

theorem lens_only (f : Equiv.Perm A) (g : Equiv.Perm B) (d : A) (e : B)
    (hf : f d ≠ d) (hg : g e ≠ e) {x : A ⊕ B}
    (h : (splice f g d e).SameCycle (Sum.inl d) x) : x=Sum.inl d ∨ x=Sum.inr e := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    rcases ih with h|h
    · rw [h,lens_left f g d e hf hg]; exact Or.inr rfl
    · rw [h,lens_right f g d e hf hg]; exact Or.inl rfl

theorem outside_preserved (f : Equiv.Perm A) (g : Equiv.Perm B) (d : A) (e : B)
    (hf : f d ≠ d) (hg : g e ≠ e) {x y : A ⊕ B}
    (hx : x≠Sum.inl d) (hxe : x≠Sum.inr e)
    (hy : y≠Sum.inl d) (hye : y≠Sum.inr e)
    (hxy : (Equiv.swap (Sum.inl (f d)) (Sum.inr e)*Equiv.sumCongr f g).SameCycle x y) :
    (splice f g d e).SameCycle x y := by
  have hn : ¬(splice f g d e).SameCycle (Sum.inl d) (Sum.inr (g e)) := by
    intro h
    rcases lens_only f g d e hf hg h with h|h
    · cases h
    · exact hg (Sum.inr.inj h)
  have heq : Equiv.swap (Sum.inl d) (Sum.inr (g e))*splice f g d e =
      Equiv.swap (Sum.inl (f d)) (Sum.inr e)*Equiv.sumCongr f g := by
    simp [splice,←mul_assoc]
  rw [←heq,sameCycle_swap_mul_iff_of_not_sameCycle _ hn] at hxy
  rcases hxy with h|⟨h,_⟩|⟨_,h⟩
  · exact h
  · rcases lens_only f g d e hf hg h.symm with h|h
    · exact (hx h).elim
    · exact (hxe h).elim
  · rcases lens_only f g d e hf hg h.symm with h|h
    · exact (hy h).elim
    · exact (hye h).elim

theorem joined_outside (f : Equiv.Perm A) (g : Equiv.Perm B) (d : A) (e : B)
    (hf : f d ≠ d) (hg : g e ≠ e) {x : A} {y : B}
    (hx : x≠d) (hy : y≠e) (hxd : f.SameCycle x d) (hey : g.SameCycle e y) :
    (splice f g d e).SameCycle (Sum.inl x) (Sum.inr y) := by
  apply outside_preserved f g d e hf hg
    (by simpa using hx) (by simp) (by simp) (by simpa using hy)
  apply (sameCycle_swap_mul_iff_of_not_sameCycle _ (sum_not_sameCycle f g (f d) e)).mpr
  right; left
  constructor
  · exact SourceCountingReduction.ClauseRibbon.sameCycle_map f (Equiv.sumCongr f g) Sum.inl
      (fun _=>rfl) hxd.apply_right
  · exact SourceCountingReduction.ClauseRibbon.sameCycle_map g (Equiv.sumCongr f g) Sum.inr
      (fun _=>rfl) hey.symm

#print axioms joined_outside
end CountingColorMixerFaces
