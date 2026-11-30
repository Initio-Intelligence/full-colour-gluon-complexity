import GluonHardness.CountingCoarseBoundary

/-! The unspliced cut restriction has one cycle per wheel and one per edge. -/
noncomputable section
namespace CountingCoarseBoundary
open Color.MedialNetwork CoalitionRibbonSplice CombinatorialMap.EdgeInsertion
open SourceCountingReduction.ClauseRibbon
set_option maxHeartbeats 1000000

theorem wheel_cycles (N : Nat) : orbitCount (shift N).symm=N := by
  have hc : ∀p : Fin 3,Equiv.Perm.SameCycle portNext.symm 0 p := by decide +kernel
  have he := orbitLabelEquiv (shift N).symm Prod.fst (fun v=>(v,0))
    (fun _=>rfl) (fun _=>rfl) (by
      rintro ⟨v,p⟩
      exact sameCycle_map portNext.symm (shift N).symm (fun q=>(v,q)) (fun _=>rfl) (hc p))
  simpa only [orbitCount,Fintype.card_fin] using Fintype.card_congr he

theorem edge_base_cycles (M : Nat) : orbitCount (edgeBase M)=M := by
  let label : Dart M ⊕ Dart M → Fin M := Sum.elim Prod.fst Prod.fst
  let rep : Fin M → Dart M ⊕ Dart M := fun e=>.inl (e,0)
  have hs : ∀x,label (edgeBase M x)=label x := by
    rintro (⟨e,s⟩|⟨e,s⟩) <;> fin_cases s <;> rfl
  have hr : ∀x,(edgeBase M).SameCycle (rep (label x)) x := by
    rintro (⟨e,s⟩|⟨e,s⟩) <;> fin_cases s
    · exact Equiv.Perm.SameCycle.refl _ _
    · have h := (Equiv.Perm.SameCycle.refl (edgeBase M) (rep e)).pow_right (n:=2)
      exact h
    · exact (Equiv.Perm.SameCycle.refl (edgeBase M) (rep e)).apply_right
    · have h := (Equiv.Perm.SameCycle.refl (edgeBase M) (rep e)).pow_right (n:=3)
      exact h
  have he := orbitLabelEquiv (edgeBase M) label rep hs (fun _=>rfl) hr
  simpa only [orbitCount,Fintype.card_fin] using Fintype.card_congr he

theorem base_cycles (N M : Nat) : orbitCount (base N M)=N+M := by
  rw [base,orbitCount_sum,wheel_cycles,edge_base_cycles]

#print axioms base_cycles
end CountingCoarseBoundary
