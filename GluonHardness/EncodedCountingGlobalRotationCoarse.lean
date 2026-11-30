import GluonHardness.CountingCoarseEnumeration
import GluonHardness.EncodedCountingGlobalRotation
import GluonHardness.EncodedCoalitionInputSemantics

/-! The executed finite splice inverse agrees with the actual coarse
permutation, using lookup and inverse lookup in the literal incidence table. -/
namespace EncodedCountingGlobalRotationCoarse
open CountingCoarseEnumeration CoalitionRibbonSplice Color.MedialNetwork
open SourceCountingReduction.EncodedCoalitionInputSemantics
open EncodedCountingGlobalRotation
set_option backward.isDefEq.respectTransparency false

theorem next_val (p : Fin 3) : (portNext p).val=(p.val+1)%3 := by fin_cases p <;> rfl
theorem prev_val (p : Fin 3) : (portNext.symm p).val=(p.val+2)%3 := by fin_cases p <;> rfl

theorem wheel (ι : Incidence N M) (r : Nat) (v : Fin N) (p : Fin 3) :
    coarseInverse (input ι,r) (3*v.val+p.val)=
      (enumeration N M ((CountingCoarseBoundary.splice ι).symm (.inl (v,p)))).val := by
  rw [inverse_wheel]
  unfold coarseInverse
  simp only [show (input ι).1=(N,M) from rfl]
  rw [ite_eq_left (show 3*v.val+p.val<3*N by omega)]
  have hd : (3*v.val+p.val)/3=v.val := by omega
  have hm : (3*v.val+p.val)%3=p.val := by omega
  rw [hd,hm,←prev_val]
  rw [input_idxOf ι (v,portNext.symm p)]
  simp [shift,sourceRotation,Nat.add_assoc,Prod.map]

theorem front (ι : Incidence N M) (r : Nat) (e : Fin M) (s : Fin 2) :
    coarseInverse (input ι,r) (3*N+2*e.val+s.val)=
      (enumeration N M ((CountingCoarseBoundary.splice ι).symm (.inr (.inl (e,s))))).val := by
  rw [inverse_front]
  unfold coarseInverse
  simp only [show (input ι).1=(N,M) from rfl]
  rw [ite_eq_right (show ¬3*N+2*e.val+s.val<3*N by omega),
    ite_eq_left (show 3*N+2*e.val+s.val<3*N+2*M by omega)]
  have he : 3*N+2*e.val+s.val-3*N=2*e.val+s.val := by omega
  rw [he,input_get ι (e,s)]

theorem back (ι : Incidence N M) (r : Nat) (e : Fin M) (s : Fin 2) :
    coarseInverse (input ι,r) (3*N+2*M+2*e.val+s.val)=
      (enumeration N M ((CountingCoarseBoundary.splice ι).symm (.inr (.inr (e,s))))).val := by
  rw [inverse_back]
  unfold coarseInverse
  simp only [show (input ι).1=(N,M) from rfl]
  rw [ite_eq_right (show ¬3*N+2*M+2*e.val+s.val<3*N by omega),
    ite_eq_right (show ¬3*N+2*M+2*e.val+s.val<3*N+2*M by omega)]
  have he : 3*N+2*M+2*e.val+s.val-(3*N+2*M)=2*e.val+s.val := by omega
  rw [he,input_get ι (e,s),←next_val]
  rw [input_idxOf ι ((ι (e,s)).1,portNext (ι (e,s)).2)]
  simp [shift,sourceRotation,Nat.add_assoc,Prod.map]

theorem coarseInverse_eq (ι : Incidence N M) (r : Nat) (q : CountingCoarseBoundary.Cut N M) :
    coarseInverse (input ι,r) (enumeration N M q).val=
      (enumeration N M ((CountingCoarseBoundary.splice ι).symm q)).val := by
  rcases q with ⟨v,p⟩|⟨e,s⟩|⟨e,s⟩
  · rw [CountingCoarseEnumeration.wheel]; exact wheel ι r v p
  · rw [CountingCoarseEnumeration.front]; exact front ι r e s
  · rw [CountingCoarseEnumeration.back]; exact back ι r e s

#print axioms coarseInverse_eq
end EncodedCountingGlobalRotationCoarse
