import GluonHardness.CubicRegularizerRibbonTile
import GluonHardness.ClauseRibbonOrbit

/-! Attach one literal regularizer tile by identifying its degree-one terminal
with a chosen existing vertex corner. The rotation is an explicit transposition
of the disjoint source and tile rotations. -/
noncomputable section
namespace SourceCountingReduction.CubicRegularizerRibbon
open CoalitionRibbonSplice CombinatorialMap.EdgeInsertion ClauseRibbon
open Color.MedialNetwork Color.RibbonEuler
variable {A : Type*} [Fintype A] [DecidableEq A]

def sumCycleEquiv {B : Type*} [Fintype B] [DecidableEq B]
    (σ : Equiv.Perm A) (γ : Equiv.Perm B) :
    Cycles (Equiv.sumCongr σ γ) ≃ Cycles σ ⊕ Cycles γ :=
  orbitLabelEquiv _ (Sum.elim (fun a => Sum.inl (cycleMk σ a)) (fun b => Sum.inr (cycleMk γ b)))
    (Sum.elim (fun q => Sum.inl q.out) (fun q => Sum.inr q.out))
    (by rintro (a|b) <;> simp)
    (by
      rintro (q|q)
      · exact congrArg Sum.inl (Quotient.out_eq q)
      · exact congrArg Sum.inr (Quotient.out_eq q))
    (by
      rintro (a|b)
      · exact sameCycle_map σ (Equiv.sumCongr σ γ) Sum.inl (fun _ => rfl) (cycle_out σ a)
      · exact sameCycle_map γ (Equiv.sumCongr σ γ) Sum.inr (fun _ => rfl) (cycle_out γ b))

theorem orbitCount_sum {B : Type*} [Fintype B] [DecidableEq B]
    (σ : Equiv.Perm A) (γ : Equiv.Perm B) :
    orbitCount (Equiv.sumCongr σ γ)=orbitCount σ+orbitCount γ := by
  have h := Fintype.card_congr (sumCycleEquiv σ γ)
  simpa only [Fintype.card_sum,orbitCount,Cycles] using h

theorem sum_not_sameCycle {B : Type*} [Fintype B] [DecidableEq B]
    (σ : Equiv.Perm A) (γ : Equiv.Perm B) (a : A) (b : B) :
    ¬Equiv.Perm.SameCycle (Equiv.sumCongr σ γ) (.inl a) (.inr b) := by
  intro h
  have he := congrArg (sumCycleEquiv σ γ) (Quotient.sound h)
  change (Sum.inl (cycleMk σ a) : Cycles σ ⊕ Cycles γ)=Sum.inr (cycleMk γ b) at he
  cases he

abbrev WedgeDart (A : Type*) := A ⊕ Dart 8

def baseRotation (σ : Equiv.Perm A) : Equiv.Perm (WedgeDart A) :=
  Equiv.sumCongr σ Tile.rotation
def edgeFlip (τ : Equiv.Perm A) : Equiv.Perm (WedgeDart A) :=
  Equiv.sumCongr τ (edgeSwitch (fun _ => true))
def rotation (σ : Equiv.Perm A) (a : A) : Equiv.Perm (WedgeDart A) :=
  Equiv.swap (.inl a) (.inr Tile.terminal) * baseRotation σ
def boundary (σ τ : Equiv.Perm A) (a : A) : Equiv.Perm (WedgeDart A) :=
  (edgeFlip τ).trans (rotation σ a).symm

theorem rotation_inl (σ : Equiv.Perm A) (a d : A) :
    rotation σ a (.inl d)=if σ d=a then .inr Tile.terminal else .inl (σ d) := by
  by_cases h : σ d=a <;> simp [rotation,baseRotation,Equiv.Perm.mul_apply,
    Equiv.swap_apply_def,h]

theorem rotation_inr (σ : Equiv.Perm A) (a : A) (d : Dart 8) :
    rotation σ a (.inr d)=if d=Tile.terminal then .inl a else .inr (Tile.rotation d) := by
  by_cases h : d=Tile.terminal
  · subst d
    simp [rotation,baseRotation,Equiv.Perm.mul_apply,Tile.terminal_fixed]
  · have hn : Tile.rotation d≠Tile.terminal := by
      intro he
      exact h (Tile.rotation.injective (he.trans Tile.terminal_fixed.symm))
    simp [rotation,baseRotation,Equiv.Perm.mul_apply,Equiv.swap_apply_def,h,hn]

theorem vertex_count (σ : Equiv.Perm A) (a : A) :
    orbitCount (rotation σ a)=orbitCount σ+5 := by
  have h := orbitCount_swap_mul_of_not_sameCycle (baseRotation σ)
    (p := Sum.inl a) (q := Sum.inr Tile.terminal) (by simp)
    (sum_not_sameCycle σ Tile.rotation a Tile.terminal)
  change orbitCount (Equiv.sumCongr σ Tile.rotation)=orbitCount (rotation σ a)+1 at h
  rw [orbitCount_sum,show orbitCount Tile.rotation=6 from Tile.vertex_cycles] at h
  omega

theorem base_boundary (σ τ : Equiv.Perm A) :
    (baseRotation σ)⁻¹ * edgeFlip τ=
      Equiv.sumCongr (τ.trans σ.symm) (boundaryPermutation Tile.rotation (selected Finset.univ)) := by
  ext d
  rcases d with d|d
  · rfl
  · change Sum.inr (Tile.rotation.symm (edgeSwitch (fun _ => true) d))=
      Sum.inr (Tile.rotation.symm (edgeSwitch (selected Finset.univ) d))
    rw [edgeSwitch_full]

theorem boundary_splice (σ τ : Equiv.Perm A) (a : A) :
    boundary σ τ a=Equiv.swap (.inl (σ.symm a)) (.inr Tile.terminal)*
      Equiv.sumCongr (τ.trans σ.symm) (boundaryPermutation Tile.rotation (selected Finset.univ)) := by
  change (Equiv.swap (.inl a) (.inr Tile.terminal)*baseRotation σ)⁻¹*edgeFlip τ=_
  rw [mul_inv_rev,Equiv.swap_inv,Equiv.mul_swap_eq_swap_mul,mul_assoc,base_boundary]
  congr 2

theorem face_count (σ τ : Equiv.Perm A) (a : A) :
    orbitCount (boundary σ τ a)=orbitCount (τ.trans σ.symm)+3 := by
  have h := orbitCount_swap_mul_of_not_sameCycle
    (Equiv.sumCongr (τ.trans σ.symm) (boundaryPermutation Tile.rotation (selected Finset.univ)))
    (p := Sum.inl (σ.symm a)) (q := Sum.inr Tile.terminal) (by simp)
    (sum_not_sameCycle (τ.trans σ.symm)
      (boundaryPermutation Tile.rotation (selected Finset.univ)) (σ.symm a) Tile.terminal)
  rw [←boundary_splice,orbitCount_sum,
    show orbitCount (boundaryPermutation Tile.rotation (selected Finset.univ))=4 from Tile.face_cycles] at h
  omega

#print axioms vertex_count
#print axioms face_count
end SourceCountingReduction.CubicRegularizerRibbon
