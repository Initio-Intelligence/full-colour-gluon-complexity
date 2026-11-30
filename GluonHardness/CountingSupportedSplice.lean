import GluonHardness.PermutationFirstReturnEuler
import GluonHardness.PermutationPairTransport

/-! Cycle counts for a splice supported on a chosen finite cut set. The splice
acts after the original permutation; inactive original cycles are retained. -/
noncomputable section
namespace CountingSupportedSplice
open Equiv CombinatorialMap.EdgeInsertion CoalitionRibbonSplice PermutationFirstReturn
variable {D : Type*} [Fintype D] [DecidableEq D]

theorem orbitCount_mul_comm (f p : Perm D) : orbitCount (f*p)=orbitCount (p*f) :=
  Fintype.card_congr (cycleTransport p (f*p) (p*f) (fun _=>rfl))

theorem inverse_fixes (p : Perm D) (S : Finset D) (hfix : ∀x,x∉S → p x=x) :
    ∀x,x∉S → p.symm x=x := by
  intro x hx
  apply p.injective
  rw [Equiv.apply_symm_apply,hfix x hx]

theorem inactive_count (f p : Perm D) (S : Finset D) (hfix : ∀x,x∉S → p x=x) :
    Fintype.card (Inactive (p*f) S)=Fintype.card (Inactive f S) := by
  have h := boundary_inactive_count f p.symm S (inverse_fixes p S hfix)
  have hi := Fintype.card_congr (inactiveInverseEquiv (p*f) S)
  have he : (p*f).symm=p.symm.trans f.symm := by ext x; rfl
  rw [he] at hi
  exact hi.symm.trans h

theorem cycle_count (f p : Perm D) (S : Finset D) (pS : Perm S)
    (hp : ∀x : S,(pS x).val=p x.val) (hfix : ∀x,x∉S → p x=x) :
    orbitCount (p*f)=orbitCount (pS*restrict f S)+Fintype.card (Inactive f S) := by
  have h := boundary_cycle_count f.symm p S pS hp hfix
  rw [restrict_symm,Equiv.symm_symm] at h
  have hi := Fintype.card_congr (inactiveInverseEquiv f S)
  rw [hi] at h
  change orbitCount (f*p)=orbitCount (restrict f S*pS)+_ at h
  rw [orbitCount_mul_comm f p,orbitCount_mul_comm (restrict f S) pS] at h
  exact h

#print axioms inactive_count
#print axioms cycle_count
end CountingSupportedSplice
