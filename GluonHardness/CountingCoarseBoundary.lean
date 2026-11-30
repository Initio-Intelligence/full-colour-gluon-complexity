import GluonHardness.CountingSupportedSplice
import GluonHardness.CoalitionRibbonFaces
import GluonHardness.CubicRegularizerRibbonWedge
import GluonHardness.ClauseRibbonOrbit

/-! Finite cut-role model for arbitrary wheel/edge patches. Its composite
boundary splits into one two-cycle per source dart and the source faces. -/
noncomputable section
namespace CountingCoarseBoundary
open Color.MedialNetwork CoalitionRibbonSplice CombinatorialMap.EdgeInsertion
open SourceCountingReduction.ClauseRibbon
set_option maxHeartbeats 1000000
abbrev Cut (N M : Nat) := (Fin N × Fin 3) ⊕ (Dart M ⊕ Dart M)

def edgeBase (M : Nat) : Equiv.Perm (Dart M ⊕ Dart M) where
  toFun := Sum.elim Sum.inr (fun d=>Sum.inl (edgeSwitch (fun _=>true) d))
  invFun := Sum.elim (fun d=>Sum.inr (edgeSwitch (fun _=>true) d)) Sum.inl
  left_inv := by rintro (⟨e,s⟩|⟨e,s⟩) <;> fin_cases s <;> rfl
  right_inv := by rintro (⟨e,s⟩|⟨e,s⟩) <;> fin_cases s <;> rfl

def base (N M : Nat) : Equiv.Perm (Cut N M) := Equiv.sumCongr (shift N).symm (edgeBase M)

def splice (ι : Incidence N M) : Equiv.Perm (Cut N M) where
  toFun := Sum.elim (fun q=>.inr (.inl (ι.symm q)))
    (Sum.elim (fun d=>.inr (.inr ((sourceRotation ι).symm d))) (fun d=>.inl (shift N (ι d))))
  invFun := Sum.elim (fun q=>.inr (.inr (ι.symm ((shift N).symm q))))
    (Sum.elim (fun d=>.inl (ι d)) (fun d=>.inr (.inl (sourceRotation ι d))))
  left_inv := by rintro (q|d|d) <;> simp [sourceRotation]
  right_inv := by rintro (q|d|d) <;> simp [sourceRotation]

def boundary (ι : Incidence N M) : Equiv.Perm (Cut N M) := splice ι*base N M

theorem boundary_wheel (ι : Incidence N M) (q : Fin N × Fin 3) :
    boundary ι (.inl q)=.inr (.inl (ι.symm ((shift N).symm q))) := rfl

theorem boundary_front (ι : Incidence N M) (d : Dart M) :
    boundary ι (.inr (.inl d))=.inl (shift N (ι d)) := rfl

theorem boundary_back (ι : Incidence N M) (d : Dart M) :
    boundary ι (.inr (.inr d))=.inr (.inr (sourceBoundary ι d)) := rfl

def reduced (ι : Incidence N M) : Equiv.Perm ((Dart M × Fin 2) ⊕ Dart M) :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.swap 0 1)) (sourceBoundary ι)

def coordinates (ι : Incidence N M) : Cut N M ≃ (Dart M × Fin 2) ⊕ Dart M where
  toFun := Sum.elim (fun q=>.inl (ι.symm ((shift N).symm q),0))
    (Sum.elim (fun d=>.inl (d,1)) Sum.inr)
  invFun := Sum.elim (fun ds=>if ds.2=0 then .inl (shift N (ι ds.1)) else .inr (.inl ds.1))
    (fun d=>.inr (.inr d))
  left_inv := by rintro (q|d|d) <;> simp
  right_inv := by
    rintro (⟨d,s⟩|d)
    · fin_cases s <;> simp
    · rfl

theorem coordinates_boundary (ι : Incidence N M) (x : Cut N M) :
    coordinates ι (boundary ι x)=reduced ι (coordinates ι x) := by
  rcases x with q|d|d
  · simp [boundary_wheel,coordinates,reduced]
  · simp [boundary_front,coordinates,reduced]
  · rfl

theorem orbitCount_sum {A B : Type*} [Fintype A] [Fintype B]
    (f : Equiv.Perm A) (g : Equiv.Perm B) :
    orbitCount (Equiv.sumCongr f g)=orbitCount f+orbitCount g := by
  classical
  simpa only [orbitCount,Cycles,Fintype.card_sum] using
    Fintype.card_congr (SourceCountingReduction.CubicRegularizerRibbon.sumCycleEquiv f g)

theorem pair_cycles (M : Nat) :
    orbitCount (Equiv.prodCongr (Equiv.refl (Dart M)) (Equiv.swap (0 : Fin 2) 1))=2*M := by
  let f : Equiv.Perm (Dart M × Fin 2) := Equiv.prodCongr (Equiv.refl _) (Equiv.swap 0 1)
  have he := orbitLabelEquiv f Prod.fst (fun d=>(d,0)) (fun _=>rfl) (fun _=>rfl) (by
    rintro ⟨d,s⟩
    fin_cases s
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact (Equiv.Perm.SameCycle.refl f (d,0)).apply_right)
  simpa only [f,orbitCount,Fintype.card_prod,Fintype.card_fin,Nat.mul_comm] using Fintype.card_congr he

theorem boundary_cycles (ι : Incidence N M) :
    orbitCount (boundary ι)=2*M+orbitCount (sourceBoundary ι) := by
  have h := Fintype.card_congr (cycleTransport (coordinates ι) (boundary ι) (reduced ι)
    (coordinates_boundary ι))
  change orbitCount (boundary ι)=orbitCount (reduced ι) at h
  rw [h,reduced,orbitCount_sum,pair_cycles]

#print axioms boundary_cycles
end CountingCoarseBoundary
