import GluonHardness.CountingCoarseTransfer

/-! The cut splice has exactly one three-cycle per source wheel port. -/
noncomputable section
namespace CountingCoarseBoundary
open Color.MedialNetwork CoalitionRibbonSplice CombinatorialMap.EdgeInsertion
open SourceCountingReduction.ClauseRibbon
set_option maxHeartbeats 1000000

theorem card_cut (N M : Nat) : Fintype.card (Cut N M)=3*N+4*M := by
  simp only [Cut,Dart,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  omega

theorem splice_cycles (ι : Incidence N M) : orbitCount (splice ι)=3*N := by
  let label : Cut N M → Fin N × Fin 3 :=
    Sum.elim id (Sum.elim (fun d=>ι d) (fun d=>shift N (ι d)))
  let rep : Fin N × Fin 3 → Cut N M := Sum.inl
  have hs : ∀x,label (splice ι x)=label x := by
    rintro (q|d|d) <;> simp [label,splice,sourceRotation]
  have hr : ∀x,(splice ι).SameCycle (rep (label x)) x := by
    rintro (q|d|d)
    · exact Equiv.Perm.SameCycle.refl _ _
    · have h := (Equiv.Perm.SameCycle.refl (splice ι) (rep (ι d))).apply_right
      simpa [rep,label,splice] using h
    · have h := (Equiv.Perm.SameCycle.refl (splice ι) (rep (shift N (ι d)))).pow_right (n:=2)
      simpa [pow_succ,Equiv.Perm.mul_apply,rep,label,splice,sourceRotation] using h
  have he := orbitLabelEquiv (splice ι) label rep hs (fun _=>rfl) hr
  simpa only [orbitCount,Fintype.card_prod,Fintype.card_fin,Nat.mul_comm] using Fintype.card_congr he

#print axioms card_cut
#print axioms splice_cycles
end CountingCoarseBoundary
