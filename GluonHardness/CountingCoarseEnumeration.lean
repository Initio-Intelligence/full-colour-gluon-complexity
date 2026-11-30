import GluonHardness.CountingCoarseBoundary

/-! Explicit numeric cut ordering: wheels, front incidence darts, back darts. -/
namespace CountingCoarseEnumeration
open CountingCoarseBoundary CoalitionRibbonSplice Color.MedialNetwork

def enumeration (N M : Nat) : Cut N M ≃ Fin (3*N+4*M) :=
  (((Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv)).trans
      (finCongr (by omega))

@[simp] theorem wheel (N M : Nat) (v : Fin N) (p : Fin 3) :
    (enumeration N M (.inl (v,p))).val=3*v.val+p.val := by
  simp [enumeration,finProdFinEquiv]; omega

@[simp] theorem front (N M : Nat) (e : Fin M) (s : Fin 2) :
    (enumeration N M (.inr (.inl (e,s)))).val=3*N+2*e.val+s.val := by
  simp [enumeration,finProdFinEquiv]; omega

@[simp] theorem back (N M : Nat) (e : Fin M) (s : Fin 2) :
    (enumeration N M (.inr (.inr (e,s)))).val=3*N+2*M+2*e.val+s.val := by
  simp [enumeration,finProdFinEquiv]; omega

@[simp] theorem inverse_wheel (ι : Incidence N M) (v : Fin N) (p : Fin 3) :
    (enumeration N M ((CountingCoarseBoundary.splice ι).symm (.inl (v,p)))).val=
      3*N+2*M+2*(ι.symm ((shift N).symm (v,p))).1.val+(ι.symm ((shift N).symm (v,p))).2.val := by
  exact back N M _ _

@[simp] theorem inverse_front (ι : Incidence N M) (d : Dart M) :
    (enumeration N M ((CountingCoarseBoundary.splice ι).symm (.inr (.inl d)))).val=
      3*(ι d).1.val+(ι d).2.val := wheel N M _ _

@[simp] theorem inverse_back (ι : Incidence N M) (d : Dart M) :
    (enumeration N M ((CountingCoarseBoundary.splice ι).symm (.inr (.inr d)))).val=
      3*N+2*(sourceRotation ι d).1.val+(sourceRotation ι d).2.val := front N M _ _

#print axioms enumeration
end CountingCoarseEnumeration
