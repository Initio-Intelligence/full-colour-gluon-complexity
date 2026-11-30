import GluonHardness.CubicRegularizerRibbonWedge

/-! Attachment of the connected regularizer tile preserves the exact source
connectivity quotient; together with the cycle counts this preserves Euler. -/
noncomputable section
namespace SourceCountingReduction.CubicRegularizerRibbon
open CoalitionRibbonSplice CombinatorialMap.EdgeInsertion
open Color.MedialNetwork Color.RibbonEuler
variable {A : Type*} [Fintype A] [DecidableEq A]

def component (σ τ : Equiv.Perm A) (a : A) (d : WedgeDart A) :=
  pairMk (rotation σ a) (edgeFlip τ) d

theorem component_old_rotation (σ τ : Equiv.Perm A) (a d : A) :
    component σ τ a (.inl d)=component σ τ a (.inl (σ d)) := by
  have h := pair_rotation (rotation σ a) (edgeFlip τ) (.inl d)
  by_cases hd : σ d=a
  · have h' := pair_rotation (rotation σ a) (edgeFlip τ) (.inr Tile.terminal)
    simp only [rotation_inl,hd,ite_true] at h
    simp only [rotation_inr,ite_true] at h'
    simpa only [component,hd] using h.trans h'
  · simpa only [component,rotation_inl,hd,ite_false] using h

theorem component_old_edge (σ τ : Equiv.Perm A) (a d : A) :
    component σ τ a (.inl d)=component σ τ a (.inl (τ d)) :=
  pair_edge (rotation σ a) (edgeFlip τ) (.inl d)

theorem component_tile_rotation (σ τ : Equiv.Perm A) (a : A) (d : Dart 8) :
    component σ τ a (.inr d)=component σ τ a (.inr (Tile.rotation d)) := by
  by_cases hd : d=Tile.terminal
  · subst d
    rw [Tile.terminal_fixed]
  · simpa only [component,rotation_inr,hd,ite_false] using
      pair_rotation (rotation σ a) (edgeFlip τ) (.inr d)

theorem component_tile_edge (σ τ : Equiv.Perm A) (a : A) (d : Dart 8) :
    component σ τ a (.inr d)=component σ τ a (.inr (edgeSwitch (fun _ => true) d)) :=
  pair_edge (rotation σ a) (edgeFlip τ) (.inr d)

def tileComponentMap (σ τ : Equiv.Perm A) (a : A) :
    PairComponents Tile.rotation (edgeSwitch (fun _ => true)) →
      PairComponents (rotation σ a) (edgeFlip τ) :=
  Quot.lift (fun d => component σ τ a (.inr d)) (by
    intro d e h
    rcases h with rfl|rfl
    · exact component_tile_rotation σ τ a d
    · exact component_tile_edge σ τ a d)

theorem component_tile_terminal (σ τ : Equiv.Perm A) (a : A) (d : Dart 8) :
    component σ τ a (.inr d)=component σ τ a (.inr Tile.terminal) := by
  have hc : Fintype.card (PairComponents Tile.rotation (edgeSwitch (fun _ => true)))=1 :=
    (Fintype.card_congr (standardComponents Tile.rotation)).trans Tile.connected
  haveI : Subsingleton (PairComponents Tile.rotation (edgeSwitch (fun _ => true))) :=
    Fintype.card_le_one_iff_subsingleton.mp (by omega)
  exact congrArg (tileComponentMap σ τ a)
    (Subsingleton.elim (pairMk Tile.rotation (edgeSwitch (fun _ => true)) d)
      (pairMk Tile.rotation (edgeSwitch (fun _ => true)) Tile.terminal))

theorem component_tile_old (σ τ : Equiv.Perm A) (a : A) (d : Dart 8) :
    component σ τ a (.inr d)=component σ τ a (.inl a) := by
  have h := pair_rotation (rotation σ a) (edgeFlip τ) (.inr Tile.terminal)
  simp only [rotation_inr,ite_true] at h
  exact (component_tile_terminal σ τ a d).trans h

def sourceComponent (σ τ : Equiv.Perm A) (a : A) : WedgeDart A → PairComponents σ τ :=
  Sum.elim (pairMk σ τ) (fun _ => pairMk σ τ a)

theorem sourceComponent_rotation (σ τ : Equiv.Perm A) (a : A) (d : WedgeDart A) :
    sourceComponent σ τ a d=sourceComponent σ τ a (rotation σ a d) := by
  rcases d with d|d
  · by_cases hd : σ d=a
    · simp only [rotation_inl,hd,ite_true,sourceComponent,Sum.elim_inl,Sum.elim_inr]
      simpa only [hd] using pair_rotation σ τ d
    · simp only [rotation_inl,hd,ite_false,sourceComponent,Sum.elim_inl]
      exact pair_rotation σ τ d
  · rw [rotation_inr]
    split_ifs <;> rfl

theorem sourceComponent_edge (σ τ : Equiv.Perm A) (a : A) (d : WedgeDart A) :
    sourceComponent σ τ a d=sourceComponent σ τ a (edgeFlip τ d) := by
  rcases d with d|d
  · exact pair_edge σ τ d
  · rfl

def componentEquiv (σ τ : Equiv.Perm A) (a : A) :
    PairComponents (rotation σ a) (edgeFlip τ) ≃ PairComponents σ τ where
  toFun := Quot.lift (sourceComponent σ τ a) (by
    intro d e h
    rcases h with rfl|rfl
    · exact sourceComponent_rotation σ τ a d
    · exact sourceComponent_edge σ τ a d)
  invFun := Quot.lift (fun d => component σ τ a (.inl d)) (by
    intro d e h
    rcases h with rfl|rfl
    · exact component_old_rotation σ τ a d
    · exact component_old_edge σ τ a d)
  left_inv q := by
    induction q using Quot.ind with
    | mk d =>
      rcases d with d|d
      · rfl
      · exact (component_tile_old σ τ a d).symm
  right_inv q := by induction q using Quot.ind with | mk d => rfl

theorem component_count (σ τ : Equiv.Perm A) (a : A) :
    Fintype.card (PairComponents (rotation σ a) (edgeFlip τ))=Fintype.card (PairComponents σ τ) :=
  Fintype.card_congr (componentEquiv σ τ a)

theorem euler_defect_preserved (σ τ : Equiv.Perm A) (a : A) (m : Nat) :
    (orbitCount (rotation σ a) : Int)-(m+8)+orbitCount (boundary σ τ a)-
        2*Fintype.card (PairComponents (rotation σ a) (edgeFlip τ))=
      (orbitCount σ : Int)-m+orbitCount (τ.trans σ.symm)-2*Fintype.card (PairComponents σ τ) := by
  rw [vertex_count,face_count,component_count]
  push_cast
  ring

theorem genus_zero (σ τ : Equiv.Perm A) (a : A) (m : Nat)
    (hsource : (orbitCount σ : Int)-m+orbitCount (τ.trans σ.symm)=
      2*Fintype.card (PairComponents σ τ)) :
    (orbitCount (rotation σ a) : Int)-(m+8)+orbitCount (boundary σ τ a)=
      2*Fintype.card (PairComponents (rotation σ a) (edgeFlip τ)) := by
  have h := euler_defect_preserved σ τ a m
  omega

#print axioms componentEquiv
#print axioms euler_defect_preserved
#print axioms genus_zero
end SourceCountingReduction.CubicRegularizerRibbon
