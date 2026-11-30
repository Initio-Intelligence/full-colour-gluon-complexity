import GluonHardness.CubicRegularizerRibbonWedge
import GluonHardness.PermutationPairTransport

/-! Two distinct boundary-vertex identifications: exact vertex and face cycle
counts for an oriented planar edge amalgamation. Endpoint labels and the
executed strip are handled separately. -/
noncomputable section
namespace CountingColorMixerGluing
open CombinatorialMap.EdgeInsertion
open SourceCountingReduction.CubicRegularizerRibbon
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def rotation (σ : Equiv.Perm A) (γ : Equiv.Perm B) (a b : A) (u v : B) : Equiv.Perm (A ⊕ B) :=
  Equiv.swap (Sum.inl b) (Sum.inr v) * (Equiv.swap (Sum.inl a) (Sum.inr u) * Equiv.sumCongr σ γ)

 theorem vertex_count (σ : Equiv.Perm A) (γ : Equiv.Perm B) (a b : A) (u v : B)
    (hab : ¬σ.SameCycle a b) (huv : ¬γ.SameCycle u v) :
    orbitCount (rotation σ γ a b u v)+2=orbitCount σ+orbitCount γ := by
  let ρ := Equiv.sumCongr σ γ
  have hcross := sum_not_sameCycle σ γ a u
  have hfirst := orbitCount_swap_mul_of_not_sameCycle ρ (p:=Sum.inl a) (q:=Sum.inr u) (by simp) hcross
  have hsecond : ¬(Equiv.swap (Sum.inl a) (Sum.inr u)*ρ).SameCycle (Sum.inl b) (Sum.inr v) := by
    rw [sameCycle_swap_mul_iff_of_not_sameCycle ρ hcross]
    rintro (h|⟨hba,hvu⟩|⟨hbu,hva⟩)
    · exact sum_not_sameCycle σ γ b v h
    · have hba' : σ.SameCycle b a := by
        have hh := congrArg (sumCycleEquiv σ γ) (Quotient.sound hba)
        change (Sum.inl (SourceCountingReduction.ClauseRibbon.cycleMk σ b) :
          SourceCountingReduction.ClauseRibbon.Cycles σ ⊕ SourceCountingReduction.ClauseRibbon.Cycles γ)=
          Sum.inl (SourceCountingReduction.ClauseRibbon.cycleMk σ a) at hh
        exact Quotient.exact (Sum.inl.inj hh)
      exact hab hba'.symm
    · exact sum_not_sameCycle σ γ b u hbu
  have hs := orbitCount_swap_mul_of_not_sameCycle _ (p:=Sum.inl b) (q:=Sum.inr v) (by simp) hsecond
  rw [orbitCount_sum] at hfirst
  change orbitCount (Equiv.swap (Sum.inl a) (Sum.inr u)*ρ)=orbitCount (rotation σ γ a b u v)+1 at hs
  omega

 theorem boundary_formula (σ τ : Equiv.Perm A) (γ η : Equiv.Perm B) (a b : A) (u v : B) :
    (rotation σ γ a b u v)⁻¹*Equiv.sumCongr τ η=
      Equiv.swap (Sum.inl (σ.symm a)) (Sum.inr (γ.symm u))*
      (Equiv.swap (Sum.inl (σ.symm b)) (Sum.inr (γ.symm v))*
      Equiv.sumCongr (σ⁻¹*τ) (γ⁻¹*η)) := by
  let ρ := Equiv.sumCongr σ γ
  let E := Equiv.sumCongr τ η
  let sa := Equiv.swap (Sum.inl a) (Sum.inr u)
  let sb := Equiv.swap (Sum.inl b) (Sum.inr v)
  let sa' := Equiv.swap (Sum.inl (σ.symm a)) (Sum.inr (γ.symm u))
  let sb' := Equiv.swap (Sum.inl (σ.symm b)) (Sum.inr (γ.symm v))
  have ha : ρ⁻¹*sa=sa'*ρ⁻¹ := Equiv.mul_swap_eq_swap_mul _ _ _
  have hb : ρ⁻¹*sb=sb'*ρ⁻¹ := Equiv.mul_swap_eq_swap_mul _ _ _
  change (sb*(sa*ρ))⁻¹*E=sa'*(sb'*Equiv.sumCongr (σ⁻¹*τ) (γ⁻¹*η))
  simp only [mul_inv_rev]
  have hsa : sa⁻¹=sa := Equiv.swap_inv _ _
  have hsb : sb⁻¹=sb := Equiv.swap_inv _ _
  rw [hsa,hsb]
  calc
    _ = (ρ⁻¹*sa)*sb*E := by simp only [mul_assoc]
    _ = (sa'*ρ⁻¹)*sb*E := by rw [ha]
    _ = sa'*(ρ⁻¹*sb)*E := by simp only [mul_assoc]
    _ = sa'*(sb'*ρ⁻¹)*E := by rw [hb]
    _ = sa'*(sb'*(ρ⁻¹*E)) := by simp only [mul_assoc]
    _ = _ := by
      have hE : ρ⁻¹*E=Equiv.sumCongr (σ⁻¹*τ) (γ⁻¹*η) := by
        ext x
        cases x <;> rfl
      rw [hE]

 theorem face_count (σ τ : Equiv.Perm A) (γ η : Equiv.Perm B) (a b : A) (u v : B)
    (hab : (σ⁻¹*τ).SameCycle (σ.symm a) (σ.symm b))
    (huv : (γ⁻¹*η).SameCycle (γ.symm u) (γ.symm v)) :
    orbitCount ((rotation σ γ a b u v)⁻¹*Equiv.sumCongr τ η)=
      orbitCount (σ⁻¹*τ)+orbitCount (γ⁻¹*η) := by
  rw [boundary_formula]
  let ρ := Equiv.sumCongr (σ⁻¹*τ) (γ⁻¹*η)
  have hc := sum_not_sameCycle (σ⁻¹*τ) (γ⁻¹*η) (σ.symm b) (γ.symm v)
  have hfirst := orbitCount_swap_mul_of_not_sameCycle ρ
    (p:=Sum.inl (σ.symm b)) (q:=Sum.inr (γ.symm v)) (by simp) hc
  have hsecond : (Equiv.swap (Sum.inl (σ.symm b)) (Sum.inr (γ.symm v))*ρ).SameCycle
      (Sum.inl (σ.symm a)) (Sum.inr (γ.symm u)) := by
    rw [sameCycle_swap_mul_iff_of_not_sameCycle ρ hc]
    right; left
    constructor
    · exact SourceCountingReduction.ClauseRibbon.sameCycle_map (σ⁻¹*τ) (Equiv.sumCongr (σ⁻¹*τ) (γ⁻¹*η)) Sum.inl (fun _=>rfl) hab
    · exact SourceCountingReduction.ClauseRibbon.sameCycle_map (γ⁻¹*η) (Equiv.sumCongr (σ⁻¹*τ) (γ⁻¹*η)) Sum.inr (fun _=>rfl) huv
  have hs := orbitCount_swap_mul_of_sameCycle _ (p:=Sum.inl (σ.symm a))
    (q:=Sum.inr (γ.symm u)) (by simp) hsecond
  rw [orbitCount_sum] at hfirst
  exact hs.trans hfirst.symm

 theorem second_not_cycle (σ : Equiv.Perm A) (γ : Equiv.Perm B) (a b : A) (u v : B)
    (hab : ¬σ.SameCycle a b) :
    ¬(Equiv.swap (Sum.inl a) (Sum.inr u)*Equiv.sumCongr σ γ).SameCycle (Sum.inl b) (Sum.inr v) := by
  have hc := sum_not_sameCycle σ γ a u
  rw [sameCycle_swap_mul_iff_of_not_sameCycle _ hc]
  rintro (h|⟨hba,hvu⟩|⟨hbu,hva⟩)
  · exact sum_not_sameCycle σ γ b v h
  · have hh := congrArg (sumCycleEquiv σ γ) (Quotient.sound hba)
    change (Sum.inl (SourceCountingReduction.ClauseRibbon.cycleMk σ b) :
      SourceCountingReduction.ClauseRibbon.Cycles σ ⊕ SourceCountingReduction.ClauseRibbon.Cycles γ)=
      Sum.inl (SourceCountingReduction.ClauseRibbon.cycleMk σ a) at hh
    exact hab (Quotient.exact (Sum.inl.inj hh)).symm
  · exact sum_not_sameCycle σ γ b u hbu

 theorem old_cycle (σ : Equiv.Perm A) (γ : Equiv.Perm B) (a b : A) (u v : B)
    (hab : ¬σ.SameCycle a b) {x y : A ⊕ B} (hxy : Equiv.Perm.SameCycle (Equiv.sumCongr σ γ) x y) :
    (rotation σ γ a b u v).SameCycle x y := by
  apply (sameCycle_swap_mul_iff_of_not_sameCycle _ (second_not_cycle σ γ a b u v hab)).mpr
  left
  exact (sameCycle_swap_mul_iff_of_not_sameCycle _ (sum_not_sameCycle σ γ a u)).mpr (Or.inl hxy)

 theorem joined_cycle (σ : Equiv.Perm A) (γ : Equiv.Perm B) (a b : A) (u v : B)
    (hab : ¬σ.SameCycle a b) : (rotation σ γ a b u v).SameCycle (Sum.inl a) (Sum.inr u) := by
  apply (sameCycle_swap_mul_iff_of_not_sameCycle _ (second_not_cycle σ γ a b u v hab)).mpr
  left
  exact sameCycle_swap_mul_of_not_sameCycle _ (sum_not_sameCycle σ γ a u)

 theorem pair_eq_of_sameCycle {D : Type*} [Finite D] (σ τ : Equiv.Perm D) {x y : D}
    (h : σ.SameCycle x y) : CoalitionRibbonSplice.pairMk σ τ x=CoalitionRibbonSplice.pairMk σ τ y := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact ih.trans (CoalitionRibbonSplice.pair_rotation σ τ _)

 theorem component_count (σ τ : Equiv.Perm A) (γ η : Equiv.Perm B) (a b : A) (u v : B)
    (hab : ¬σ.SameCycle a b)
    (hcA : Fintype.card (CoalitionRibbonSplice.PairComponents σ τ)=1)
    (hcB : Fintype.card (CoalitionRibbonSplice.PairComponents γ η)=1) :
    Fintype.card (CoalitionRibbonSplice.PairComponents (rotation σ γ a b u v) (Equiv.sumCongr τ η))=1 := by
  let R := rotation σ γ a b u v
  let E := Equiv.sumCongr τ η
  let K := CoalitionRibbonSplice.PairComponents R E
  let mk : A ⊕ B → K := CoalitionRibbonSplice.pairMk R E
  have hs (x y : A ⊕ B) (hxy : Equiv.Perm.SameCycle (Equiv.sumCongr σ γ) x y) : mk x=mk y :=
    pair_eq_of_sameCycle R E (old_cycle σ γ a b u v hab hxy)
  let fA : CoalitionRibbonSplice.PairComponents σ τ → K := Quot.lift (fun x=>mk (Sum.inl x)) (by
    intro x y h
    rcases h with rfl|rfl
    · exact hs _ _ (SourceCountingReduction.ClauseRibbon.sameCycle_map σ (Equiv.sumCongr σ γ) Sum.inl (fun _=>rfl)
        (Equiv.Perm.SameCycle.refl σ x).apply_right)
    · exact CoalitionRibbonSplice.pair_edge R E (Sum.inl x))
  let fB : CoalitionRibbonSplice.PairComponents γ η → K := Quot.lift (fun x=>mk (Sum.inr x)) (by
    intro x y h
    rcases h with rfl|rfl
    · exact hs _ _ (SourceCountingReduction.ClauseRibbon.sameCycle_map γ (Equiv.sumCongr σ γ) Sum.inr (fun _=>rfl)
        (Equiv.Perm.SameCycle.refl γ x).apply_right)
    · exact CoalitionRibbonSplice.pair_edge R E (Sum.inr x))
  haveI : Subsingleton (CoalitionRibbonSplice.PairComponents σ τ) :=
    Fintype.card_le_one_iff_subsingleton.mp (by omega)
  haveI : Subsingleton (CoalitionRibbonSplice.PairComponents γ η) :=
    Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hA (x : A) : mk (Sum.inl x)=mk (Sum.inl a) :=
    congrArg fA (Subsingleton.elim (CoalitionRibbonSplice.pairMk σ τ x) (CoalitionRibbonSplice.pairMk σ τ a))
  have hB (x : B) : mk (Sum.inr x)=mk (Sum.inr u) :=
    congrArg fB (Subsingleton.elim (CoalitionRibbonSplice.pairMk γ η x) (CoalitionRibbonSplice.pairMk γ η u))
  have hj : mk (Sum.inl a)=mk (Sum.inr u) := pair_eq_of_sameCycle R E (joined_cycle σ γ a b u v hab)
  have hall (x : A ⊕ B) : mk x=mk (Sum.inl a) := by
    cases x with
    | inl x => exact hA x
    | inr x => exact (hB x).trans hj.symm
  haveI : Subsingleton K := ⟨by
    intro x y
    induction x using Quot.ind with
    | mk x =>
      induction y using Quot.ind with
      | mk y => exact (hall x).trans (hall y).symm⟩
  apply Nat.le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)
  exact Fintype.card_pos_iff.mpr ⟨mk (Sum.inl a)⟩

#print axioms component_count
#print axioms vertex_count
#print axioms face_count
end CountingColorMixerGluing
