import GluonHardness.ActualInnerRecoveryRuntime
import GluonHardness.ActualOuterRecoveryRuntime
import GluonHardness.SeedRealCurrentRecovery

namespace SourceCountingReduction.ActualTwoStageRecovery
open GaussianInterpolationRuntime GaussianRecoveryRuntime
open EncodedParentCoordinates EncodedParentHierarchy
open Color

abbrev Row := Int × List (Int × GaussianFraction)
abbrev Input := ((List Nat × List Nat) × Nat) × List Row

def recover (x : Input) : GaussianFraction :=
  ActualOuterRecovery.recover (x.1,x.2.map (fun r =>
    (r.1,ActualInnerRecovery.recover ((x.1.1,(x.1.2,r.1)),r.2))))

theorem recover_correct (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat)
    (outer : Fin (SeedRealCurrentRecovery.outerCount n) → Nat)
    (inner : Fin (SeedRealCurrentRecovery.outerCount n) → Fin (SeedRealCurrentRecovery.innerCount n) → Int)
    (values : Fin (SeedRealCurrentRecovery.outerCount n) → Fin (SeedRealCurrentRecovery.innerCount n) → GaussianFraction)
    (ho : Function.Injective outer) (hi : ∀ i,Function.Injective (inner i))
    (hv : ∀ i a,Valid (values i a))
    (hl : ∀ i,outerLegal (parentList pz n) (parentList pw n) n (outer i : Int)=true) :
    complexValue (recover (((parentList pz n,parentList pw n),n),
      List.ofFn (fun i => ((outer i : Int),List.ofFn (fun a => (inner i a,values i a))))))=
      SeedRealCurrentRecovery.recovered pz pw n outer (fun i a => (inner i a : Complex))
        (fun i a => complexValue (values i a)) := by
  let v := fun i => ActualInnerRecovery.recover (((parentList pz n,parentList pw n),(n,(outer i : Int))),
    List.ofFn (fun a => (inner i a,values i a)))
  have hv' : ∀ i,Valid (v i) := fun i => ActualInnerRecovery.recover_valid pz pw n _ (inner i) (values i) (hv i) (hl i)
  have hi' : Function.Injective (fun i => (outer i : Int)) := by
    intro i j h
    exact ho (Int.ofNat_inj.mp h)
  unfold recover
  simp only [List.map_ofFn,Function.comp_def]
  change complexValue (ActualOuterRecovery.recover (((parentList pz n,parentList pw n),n),
    List.ofFn (fun i => ((outer i : Int),v i))))=_
  trans CurrentApproximation.recovered pz pw n (fun i => ((outer i : Int) : Complex)) (fun i => complexValue (v i))
  · exact ActualOuterRecovery.recover_correct pz pw n _ v hi' hv'
  have he (i) := ActualInnerRecovery.recover_correct pz pw n (outer i : Int)
    (inner i) (values i) (hi i) (hv i) (hl i)
  simp only [Int.cast_natCast] at he ⊢
  unfold SeedRealCurrentRecovery.recovered
  congr 1
  funext i
  exact he i

theorem recover_valid (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat)
    {m l : Nat} (outer : Fin m → Int) (inner : Fin m → Fin l → Int)
    (values : Fin m → Fin l → GaussianFraction) (hv : ∀ i a,Valid (values i a))
    (hl : ∀ i,outerLegal (parentList pz n) (parentList pw n) n (outer i)=true) :
    Valid (recover (((parentList pz n,parentList pw n),n),
      List.ofFn (fun i => (outer i,List.ofFn (fun a => (inner i a,values i a)))))) := by
  unfold recover
  simp only [List.map_ofFn,Function.comp_def]
  apply ActualOuterRecovery.recover_valid
  intro i
  exact ActualInnerRecovery.recover_valid pz pw n _ (inner i) (values i) (hv i) (hl i)

#print axioms recover_valid
#print axioms recover_correct
end SourceCountingReduction.ActualTwoStageRecovery
