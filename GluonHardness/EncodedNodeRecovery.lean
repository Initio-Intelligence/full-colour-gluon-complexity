import GluonHardness.EncodedLegalNodes
import GluonHardness.SeedSpecifiedRecovery

/-! The literal bounded scans supply the nodes of the finite relative-oracle
recovery theorem. No choice of nodes occurs in these array definitions. -/
namespace Color.EncodedNodeRecovery
open EncodedParentCoordinates EncodedParentHierarchy EncodedLegalNodes SeedAngularCurrent

def outer (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : ℕ) (i : Fin (outerCount n)) : ℕ :=
  (outerNodes (parentList pz n) (parentList pw n) n).get
    ⟨i.val,by rw [outerNodes_length]; exact i.isLt⟩

theorem outer_spec (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : ℕ) (i : Fin (outerCount n)) :
    outer pz pw n i≤2*outerCount n ∧
      MetricCurrentEvolution.Legal hardZ hardW pz pw n (outer pz pw n i : ℂ) :=
  outerNodes_legal pz pw n _ (List.get_mem _ _)

theorem outer_injective (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : ℕ) :
    Function.Injective (outer pz pw n) := by
  intro a b h
  have he := List.nodup_iff_injective_get.mp (outerNodes_nodup pz pw n) h
  exact Fin.ext (congrArg (fun x : Fin (outerNodes (parentList pz n) (parentList pw n) n).length => x.val) he)

def inner (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : ℕ) (i : Fin (outerCount n))
    (a : Fin (innerCount n)) : ℕ :=
  (innerNodes (parentList pz n) (parentList pw n) n (outer pz pw n i : ℤ)).get
    ⟨a.val,by rw [innerNodes_length pz pw n _ (by simpa using (outer_spec pz pw n i).2)]; exact a.isLt⟩

theorem inner_spec (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : ℕ) (i : Fin (outerCount n))
    (a : Fin (innerCount n)) : inner pz pw n i a≤2*innerCount n ∧
    PolynomialCurrentPath.Legal
      (RealSliceCurrent.Zpath hardZ hardW pz pw (outer pz pw n i))
      (RealSliceCurrent.Wpath hardZ hardW pz pw (outer pz pw n i)) n (inner pz pw n i a : ℂ) := by
  simpa only [inner,Int.cast_natCast] using
    innerNodes_legal pz pw n (outer pz pw n i : ℤ) _ (List.get_mem _ _)

theorem inner_injective (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : ℕ) (i : Fin (outerCount n)) :
    Function.Injective (inner pz pw n i) := by
  intro a b h
  have he := List.nodup_iff_injective_get.mp (innerNodes_nodup pz pw n (outer pz pw n i : ℤ)) h
  exact Fin.ext (congrArg (fun x : Fin (innerNodes (parentList pz n) (parentList pw n) n (outer pz pw n i : ℤ)).length => x.val) he)

theorem oracle_error (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n L k p : ℕ)
    (hk : L+SeedPhysicalRecovery.softGuard n≤k)
    (hp : L+SeedOracleRecovery.oracleGuard n≤p)
    (answers : Fin (outerCount n) → Fin (innerCount n) → ℝ)
    (ha : ∀ i a, |answers i a-SeedOracleRecovery.rawValue pz pw n (outer pz pw n i) (inner pz pw n i a) k|≤
      (1/2 : ℝ)^p*SeedOracleRecovery.rawValue pz pw n (outer pz pw n i) (inner pz pw n i a) k) :
    ‖SeedRealCurrentRecovery.recovered pz pw n (outer pz pw n) (fun i a => (inner pz pw n i a : ℂ))
      (fun i a => SeedOracleRecovery.rescaleAnswer n k (answers i a))-
      Matrix.trace (AngularCurrentLimit.selectedEvolution pz pw FourGluonSeed.seed n)‖≤(1/2 : ℝ)^L := by
  exact SeedSpecifiedRecovery.oracle_error pz pw n L k p (outer pz pw n) (inner pz pw n)
    (outer_injective pz pw n) (fun i => (outer_spec pz pw n i).1)
    (fun i => (outer_spec pz pw n i).2) (inner_injective pz pw n)
    (fun i a => (inner_spec pz pw n i a).1) (fun i a => (inner_spec pz pw n i a).2)
    hk hp answers ha

#print axioms outer_spec
#print axioms inner_spec
#print axioms oracle_error
end Color.EncodedNodeRecovery
