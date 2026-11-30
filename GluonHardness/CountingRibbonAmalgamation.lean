import GluonHardness.CountingColorMixerGluing
import GluonHardness.CountingColorMixerFaces

/-! Two distinct-vertex amalgamation preserves the old vertex cycles exactly. -/
namespace CountingRibbonAmalgamation
open CombinatorialMap.EdgeInsertion SourceCountingReduction.CubicRegularizerRibbon
open SourceCountingReduction.ClauseRibbon CountingColorMixerGluing
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem sum_left (σ : Equiv.Perm A) (γ : Equiv.Perm B) {x y : A}
    (h : Equiv.Perm.SameCycle (Equiv.sumCongr σ γ) (Sum.inl x) (Sum.inl y)) : σ.SameCycle x y := by
  have hh := congrArg (sumCycleEquiv σ γ) (Quotient.sound h)
  change (Sum.inl (cycleMk σ x) : Cycles σ ⊕ Cycles γ)=Sum.inl (cycleMk σ y) at hh
  exact Quotient.exact (Sum.inl.inj hh)

theorem sum_right (σ : Equiv.Perm A) (γ : Equiv.Perm B) {x y : B}
    (h : Equiv.Perm.SameCycle (Equiv.sumCongr σ γ) (Sum.inr x) (Sum.inr y)) : γ.SameCycle x y := by
  have hh := congrArg (sumCycleEquiv σ γ) (Quotient.sound h)
  change (Sum.inr (cycleMk γ x) : Cycles σ ⊕ Cycles γ)=Sum.inr (cycleMk γ y) at hh
  exact Quotient.exact (Sum.inr.inj hh)

theorem first_not_cross (σ : Equiv.Perm A) (γ : Equiv.Perm B) (a : A) (u v : B)
    (huv : ¬γ.SameCycle u v) (x : A) :
    ¬(Equiv.swap (Sum.inl a) (Sum.inr u)*Equiv.sumCongr σ γ).SameCycle (Sum.inl x) (Sum.inr v) := by
  rw [sameCycle_swap_mul_iff_of_not_sameCycle _ (sum_not_sameCycle σ γ a u)]
  rintro (h|⟨_,h⟩|⟨h,_⟩)
  · exact sum_not_sameCycle σ γ x v h
  · exact huv (sum_right σ γ h).symm
  · exact sum_not_sameCycle σ γ x u h

theorem first_left (σ : Equiv.Perm A) (γ : Equiv.Perm B) (a : A) (u : B) {x y : A}
    (h : (Equiv.swap (Sum.inl a) (Sum.inr u)*Equiv.sumCongr σ γ).SameCycle (Sum.inl x) (Sum.inl y)) :
    σ.SameCycle x y := by
  rw [sameCycle_swap_mul_iff_of_not_sameCycle _ (sum_not_sameCycle σ γ a u)] at h
  rcases h with h|⟨_,h⟩|⟨h,_⟩
  · exact sum_left σ γ h
  · exact (sum_not_sameCycle σ γ y u h).elim
  · exact (sum_not_sameCycle σ γ x u h).elim

theorem old_sameCycle (σ : Equiv.Perm A) (γ : Equiv.Perm B) (a b : A) (u v : B)
    (hab : ¬σ.SameCycle a b) (huv : ¬γ.SameCycle u v) (x y : A) :
    (CountingColorMixerGluing.rotation σ γ a b u v).SameCycle (Sum.inl x) (Sum.inl y) ↔ σ.SameCycle x y := by
  constructor
  · intro h
    rw [CountingColorMixerGluing.rotation,sameCycle_swap_mul_iff_of_not_sameCycle _ (second_not_cycle σ γ a b u v hab)] at h
    rcases h with h|⟨_,h⟩|⟨h,_⟩
    · exact first_left σ γ a u h
    · exact (first_not_cross σ γ a u v huv y h).elim
    · exact (first_not_cross σ γ a u v huv x h).elim
  · intro h
    exact old_cycle σ γ a b u v hab (sameCycle_map σ (Equiv.sumCongr σ γ) Sum.inl (fun _=>rfl) h)

def edgeGlue (σ τ : Equiv.Perm A) (γ η : Equiv.Perm B) (d : A) (e : B) : Equiv.Perm (A ⊕ B) :=
  CountingColorMixerGluing.rotation σ γ (σ d) (τ d) (η e) (γ e)

theorem edgeGlue_faces (σ τ : Equiv.Perm A) (γ η : Equiv.Perm B) (d : A) (e : B) :
    orbitCount ((edgeGlue σ τ γ η d e)⁻¹*Equiv.sumCongr τ η)=orbitCount (σ⁻¹*τ)+orbitCount (γ⁻¹*η) := by
  apply CountingColorMixerGluing.face_count
  · change (σ⁻¹*τ).SameCycle (σ.symm (σ d)) ((σ⁻¹*τ) d)
    rw [Equiv.symm_apply_apply]
    exact (Equiv.Perm.SameCycle.refl _ _).apply_right
  · change (γ⁻¹*η).SameCycle ((γ⁻¹*η) e) (γ.symm (γ e))
    rw [Equiv.symm_apply_apply]
    exact (Equiv.Perm.SameCycle.refl _ _).apply_left

theorem edgeGlue_boundary (σ τ : Equiv.Perm A) (γ η : Equiv.Perm B) (d : A) (e : B) :
    (edgeGlue σ τ γ η d e)⁻¹*Equiv.sumCongr τ η=
      CountingColorMixerFaces.splice (σ⁻¹*τ) (γ⁻¹*η) d e := by
  rw [edgeGlue,CountingColorMixerGluing.boundary_formula]
  simp only [Equiv.symm_apply_apply]
  rfl

theorem source_cut (σ τ : Equiv.Perm A) (d : A) (h : ¬σ.SameCycle d (τ d)) :
    ¬σ.SameCycle (σ d) (τ d) := fun he=>h ((Equiv.Perm.SameCycle.refl σ d).apply_right.trans he)

theorem target_cut (σ τ : Equiv.Perm A) (d : A) (h : ¬σ.SameCycle d (τ d)) :
    ¬σ.SameCycle (τ d) (σ d) := fun he=>source_cut σ τ d h he.symm

theorem edgeGlue_vertices (σ τ : Equiv.Perm A) (γ η : Equiv.Perm B) (d : A) (e : B)
    (hd : ¬σ.SameCycle d (τ d)) (he : ¬γ.SameCycle e (η e)) :
    orbitCount (edgeGlue σ τ γ η d e)+2=orbitCount σ+orbitCount γ :=
  CountingColorMixerGluing.vertex_count σ γ _ _ _ _ (source_cut σ τ d hd) (target_cut γ η e he)

theorem edgeGlue_old (σ τ : Equiv.Perm A) (γ η : Equiv.Perm B) (d : A) (e : B)
    (hd : ¬σ.SameCycle d (τ d)) (he : ¬γ.SameCycle e (η e)) (x y : A) :
    (edgeGlue σ τ γ η d e).SameCycle (Sum.inl x) (Sum.inl y) ↔ σ.SameCycle x y :=
  old_sameCycle σ γ _ _ _ _ (source_cut σ τ d hd) (target_cut γ η e he) x y

theorem edgeGlue_components (σ τ : Equiv.Perm A) (γ η : Equiv.Perm B) (d : A) (e : B)
    (hd : ¬σ.SameCycle d (τ d))
    (hA : Fintype.card (CoalitionRibbonSplice.PairComponents σ τ)=1)
    (hB : Fintype.card (CoalitionRibbonSplice.PairComponents γ η)=1) :
    Fintype.card (CoalitionRibbonSplice.PairComponents (edgeGlue σ τ γ η d e) (Equiv.sumCongr τ η))=1 :=
  CountingColorMixerGluing.component_count σ τ γ η _ _ _ _ (source_cut σ τ d hd) hA hB

theorem boundary_nonfixed (σ τ : Equiv.Perm A) (d : A) (hd : ¬σ.SameCycle d (τ d)) :
    (σ⁻¹*τ) d≠d := by
  intro he
  have hh := congrArg σ he
  change σ (σ.symm (τ d))=σ d at hh
  rw [Equiv.apply_symm_apply] at hh
  exact hd (hh ▸ (Equiv.Perm.SameCycle.refl σ d).apply_right)

#print axioms old_sameCycle
#print axioms edgeGlue_faces
end CountingRibbonAmalgamation
