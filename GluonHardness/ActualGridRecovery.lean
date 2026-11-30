import GluonHardness.ActualTwoStageRecovery
import GluonHardness.EncodedLegalNodes
import GluonHardness.EncodedOracleRescaling

namespace SourceCountingReduction.ActualGridRecovery
open EncodedParentCoordinates EncodedParentHierarchy EncodedLegalNodes
open GaussianInterpolationRuntime GaussianRecoveryRuntime RationalInterpolationRuntime
open Color

abbrev Parameters := (List Nat × List Nat) × (Nat × Nat)
abbrev Input := Parameters × List (List Fraction)

def scaled (n k : Nat) (y : Fraction) : GaussianFraction :=
  (EncodedOracleRescaling.rescale n k y,(0,1))

def row (p : Parameters) (j : Nat) (answers : List Fraction) : ActualTwoStageRecovery.Row :=
  ((j : Int),((innerNodes p.1.1 p.1.2 p.2.1 (j : Int)).zip answers).map
    (fun a => ((a.1 : Int),scaled p.2.1 p.2.2 a.2)))

def rows (x : Input) : List ActualTwoStageRecovery.Row :=
  ((outerNodes x.1.1.1 x.1.1.2 x.1.2.1).zip x.2).map
    (fun r => row x.1 r.1 r.2)

def recover (x : Input) : GaussianFraction :=
  ActualTwoStageRecovery.recover ((x.1.1,x.1.2.1),rows x)

theorem scaled_valid (n k : Nat) (y : Fraction) (hy : y.2≠0) : Valid (scaled n k y) :=
  ⟨EncodedOracleRescaling.valid n k y hy,by norm_num [scaled]⟩

theorem scaled_value (n k : Nat) (y : Fraction) :
    complexValue (scaled n k y)=
      (1/2 : Complex)^(k*(n*(n+1)))*((y.1 : Complex)/y.2)/7776 := by
  simp only [scaled,complexValue,value,Int.cast_zero,Int.cast_one,zero_div,
    Rat.cast_zero,mul_zero,add_zero,EncodedOracleRescaling.value]
  push_cast
  ring

def outer (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat)
    (i : Fin (SeedRealCurrentRecovery.outerCount n)) : Nat :=
  (outerNodes (parentList pz n) (parentList pw n) n).get
    ⟨i.val,by rw [outerNodes_length]; exact i.isLt⟩

theorem outer_legal (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat)
    (i : Fin (SeedRealCurrentRecovery.outerCount n)) :
    outerLegal (parentList pz n) (parentList pw n) n (outer pz pw n i : Int)=true := by
  have h := List.mem_filter.mp (List.mem_of_mem_take (List.get_mem
    (outerNodes (parentList pz n) (parentList pw n) n)
    ⟨i.val,by rw [outerNodes_length]; exact i.isLt⟩))
  exact h.2

def inner (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat)
    (i : Fin (SeedRealCurrentRecovery.outerCount n))
    (a : Fin (SeedRealCurrentRecovery.innerCount n)) : Nat :=
  (innerNodes (parentList pz n) (parentList pw n) n (outer pz pw n i : Int)).get
    ⟨a.val,by
      rw [innerNodes_length pz pw n _
        ((EncodedSeedCoordinates.outerLegal_correct pz pw n _).mp (outer_legal pz pw n i))]
      exact a.isLt⟩

theorem outer_list (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat) :
    outerNodes (parentList pz n) (parentList pw n) n=List.ofFn (outer pz pw n) := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,outerNodes_length]; rfl
  · intro i hi hj
    simp only [List.getElem_ofFn,outer,List.get_eq_getElem]

theorem inner_list (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat)
    (i : Fin (SeedRealCurrentRecovery.outerCount n)) :
    innerNodes (parentList pz n) (parentList pw n) n (outer pz pw n i : Int)=
      List.ofFn (inner pz pw n i) := by
  apply List.ext_getElem
  · rw [List.length_ofFn,innerNodes_length pz pw n _
      ((EncodedSeedCoordinates.outerLegal_correct pz pw n _).mp (outer_legal pz pw n i))]
    rfl
  · intro a ha hb
    simp only [List.getElem_ofFn,inner,List.get_eq_getElem]

theorem outer_injective (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat) :
    Function.Injective (outer pz pw n) := by
  have h := outerNodes_nodup pz pw n
  rw [outer_list] at h
  exact List.nodup_ofFn.mp h

theorem inner_injective (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat)
    (i : Fin (SeedRealCurrentRecovery.outerCount n)) :
    Function.Injective (fun a => (inner pz pw n i a : Int)) := by
  have h := innerNodes_nodup pz pw n (outer pz pw n i : Int)
  rw [inner_list] at h
  intro a b hab
  exact List.nodup_ofFn.mp h (Int.ofNat_inj.mp hab)

 theorem zip_ofFn {α β : Type*} {n : Nat} (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zip (List.ofFn g)=List.ofFn (fun i => (f i,g i)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem rows_ofFn (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n k : Nat)
    (answers : Fin (SeedRealCurrentRecovery.outerCount n) →
      Fin (SeedRealCurrentRecovery.innerCount n) → Fraction) :
    rows (((parentList pz n,parentList pw n),(n,k)),List.ofFn (fun i => List.ofFn (answers i)))=
      List.ofFn (fun i => ((outer pz pw n i : Int),List.ofFn (fun a =>
        ((inner pz pw n i a : Int),scaled n k (answers i a))))) := by
  unfold rows
  rw [outer_list,zip_ofFn,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_def,row]
  rw [inner_list,zip_ofFn,List.map_ofFn]
  rfl

theorem recover_correct (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n k : Nat)
    (answers : Fin (SeedRealCurrentRecovery.outerCount n) →
      Fin (SeedRealCurrentRecovery.innerCount n) → Fraction)
    (hv : ∀ i a,(answers i a).2≠0) :
    complexValue (recover (((parentList pz n,parentList pw n),(n,k)),
      List.ofFn (fun i => List.ofFn (answers i))))=
      SeedRealCurrentRecovery.recovered pz pw n (outer pz pw n)
        (fun i a => (inner pz pw n i a : Complex))
        (fun i a => complexValue (scaled n k (answers i a))) := by
  unfold recover
  rw [rows_ofFn]
  simpa only [Int.cast_natCast] using ActualTwoStageRecovery.recover_correct pz pw n
    (outer pz pw n) (fun i a => (inner pz pw n i a : Int))
    (fun i a => scaled n k (answers i a)) (outer_injective pz pw n)
    (inner_injective pz pw n) (fun i a => scaled_valid n k _ (hv i a)) (outer_legal pz pw n)

theorem recover_valid (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n k : Nat)
    (answers : Fin (SeedRealCurrentRecovery.outerCount n) →
      Fin (SeedRealCurrentRecovery.innerCount n) → Fraction)
    (hv : ∀ i a,(answers i a).2≠0) :
    Valid (recover (((parentList pz n,parentList pw n),(n,k)),
      List.ofFn (fun i => List.ofFn (answers i)))) := by
  unfold recover
  rw [rows_ofFn]
  exact ActualTwoStageRecovery.recover_valid pz pw n
    (fun i => (outer pz pw n i : Int)) (fun i a => (inner pz pw n i a : Int))
    (fun i a => scaled n k (answers i a)) (fun i a => scaled_valid n k _ (hv i a))
    (outer_legal pz pw n)

theorem outer_bound (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat)
    (i : Fin (SeedRealCurrentRecovery.outerCount n)) :
    outer pz pw n i≤2*SeedRealCurrentRecovery.outerCount n := by
  apply (outerNodes_legal pz pw n _ ?_).1
  rw [outer_list]
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

theorem inner_bound (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat)
    (i : Fin (SeedRealCurrentRecovery.outerCount n))
    (a : Fin (SeedRealCurrentRecovery.innerCount n)) :
    inner pz pw n i a≤2*SeedRealCurrentRecovery.innerCount n := by
  apply (innerNodes_legal pz pw n (outer pz pw n i : Int) _ ?_).1
  rw [inner_list]
  exact List.mem_ofFn.mpr ⟨a,rfl⟩

theorem inner_legal (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat)
    (i : Fin (SeedRealCurrentRecovery.outerCount n))
    (a : Fin (SeedRealCurrentRecovery.innerCount n)) :
    innerLegal (parentList pz n) (parentList pw n) n
      (outer pz pw n i : Int) (inner pz pw n i a : Int)=true := by
  have hm : inner pz pw n i a∈innerNodes (parentList pz n) (parentList pw n) n
      (outer pz pw n i : Int) := by
    rw [inner_list]
    exact List.mem_ofFn.mpr ⟨a,rfl⟩
  exact (List.mem_filter.mp (List.mem_of_mem_take hm)).2

#print axioms recover_valid
#print axioms inner_legal

#print axioms recover_correct
#print axioms rows_ofFn
#print axioms scaled_value
end SourceCountingReduction.ActualGridRecovery
