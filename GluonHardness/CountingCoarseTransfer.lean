import GluonHardness.CountingCoarseBase

/-! Transfer from the finite cut model to any actual supported boundary splice.
All restrictions and embeddings are explicit premises for the patch assembly. -/
noncomputable section
namespace CountingCoarseBoundary
open Equiv CombinatorialMap.EdgeInsertion CoalitionRibbonSplice PermutationFirstReturn
variable {D : Type*} [Fintype D] [DecidableEq D]

theorem splice_count (ι : Incidence N M) (f p : Perm D) (S : Finset D) (pS : Perm S)
    (hp : ∀x : S,(pS x).val=p x.val) (hfix : ∀x,x∉S → p x=x)
    (e : Cut N M ≃ S)
    (hf : ∀x,e (base N M x)=restrict f S (e x))
    (hs : ∀x,e (splice ι x)=pS (e x)) :
    orbitCount (p*f)+(N+M)=orbitCount f+2*M+orbitCount (sourceBoundary ι) := by
  have hb := Fintype.card_congr (cycleTransport e (base N M) (restrict f S) hf)
  change orbitCount (base N M)=orbitCount (restrict f S) at hb
  rw [base_cycles] at hb
  have hc := Fintype.card_congr (cycleTransport e (boundary ι) (pS*restrict f S) (by
    intro x
    change e (splice ι (base N M x))=pS (restrict f S (e x))
    rw [hs,hf]))
  change orbitCount (boundary ι)=orbitCount (pS*restrict f S) at hc
  rw [boundary_cycles] at hc
  have htotal := PermutationFirstReturn.cycle_count f S
  have hsplice := CountingSupportedSplice.cycle_count f p S pS hp hfix
  omega

theorem expanded_faces (ι : Incidence N M) (r : Nat)
    (f p : Perm D) (S : Finset D) (pS : Perm S)
    (hp : ∀x : S,(pS x).val=p x.val) (hfix : ∀x,x∉S → p x=x)
    (e : Cut N M ≃ S)
    (hf : ∀x,e (base N M x)=restrict f S (e x))
    (hs : ∀x,e (splice ι x)=pS (e x))
    (hcount : orbitCount f=50*N+(40*r+25)*M) :
    orbitCount (p*f)=49*N+(40*r+26)*M+orbitCount (sourceBoundary ι) := by
  have h := splice_count ι f p S pS hp hfix e hf hs
  rw [hcount] at h
  have ha : 50*N+(40*r+25)*M+2*M=(49*N+(40*r+26)*M)+(N+M) := by ring
  rw [ha] at h
  omega

#print axioms splice_count
#print axioms expanded_faces
end CountingCoarseBoundary
