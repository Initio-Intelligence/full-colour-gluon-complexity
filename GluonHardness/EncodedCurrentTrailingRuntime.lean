import GluonHardness.EncodedCurrentTrailing
import GluonHardness.EncodedCurrentDenominatorRuntime

/-! Actual polynomial-time residual-order and reconstruction-scale compiler. -/
namespace SourceCountingReduction.EncodedCurrentTrailingRuntime
open Turing.MultiTapeTM EncodedCurrentTrailing EncodedCurrentDenominator
open ParentCoordinateRuntime EncodedCurrentDenominatorRuntime
set_option maxHeartbeats 1000000

abbrev termCoefficientEncoding := encPair (encList termEncoding) encUnary
abbrev differenceEncoding := encPair parentEncoding (encPair (encPair encUnary encUnary) encUnary)
abbrev compilerEncoding := encPair (encPair parentEncoding parentEncoding) encUnary
abbrev extractionEncoding := encPair encUnary gaussianFractionEncoding

@[fun_prop] theorem termCoefficient_polytime : ComputableInPolyTime
    (fun p : List (Int × Nat) × Nat => termCoefficient p.1 p.2)
    termCoefficientEncoding encIntBin := by
  unfold termCoefficient
  apply (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.intBin_sum).comp
  apply ComputableInPolyTime.mapWithInput (encA := termEncoding)
  · fun_prop
  · fun_prop

@[fun_prop] theorem coordinateCoefficient_polytime : ComputableInPolyTime
    (fun p : List Nat × (Nat × Nat) => coordinateCoefficient p.1 p.2.1 p.2.2)
    ancestryEncoding gaussianEncoding := by
  unfold coordinateCoefficient
  fun_prop

@[fun_prop] theorem differenceCoefficient_polytime : ComputableInPolyTime
    (fun p : List Nat × ((Nat × Nat) × Nat) => differenceCoefficient p.1 p.2.1.1 p.2.1.2 p.2.2)
    differenceEncoding gaussianEncoding := by
  unfold differenceCoefficient
  fun_prop

@[fun_prop] theorem factorOrder_polytime : ComputableInPolyTime
    (fun p : List Nat × (Nat × Nat) => factorOrder p.1 p.2.1 p.2.2)
    ancestryEncoding encUnary := by
  unfold factorOrder
  have hf : ComputableInPolyTime
      (fun p : List Nat × (Nat × Nat) => (List.range (p.2.1+2)).find?
        (fun d => decide (differenceCoefficient p.1 p.2.1 p.2.2 d≠(0,0))))
      ancestryEncoding (encOption encUnary) := by
    apply ComputableInPolyTime.findWithInput (encA := encUnary)
    · fun_prop
    · have hd := differenceCoefficient_polytime.comp
        (show ComputableInPolyTime
          (fun p : (List Nat × (Nat × Nat)) × Nat => (p.1.1,(p.1.2,p.2)))
          (encPair ancestryEncoding encUnary) differenceEncoding by fun_prop)
      have ht : ComputableInPolyTime (fun z : Gaussian => decide (z≠(0,0)))
          gaussianEncoding encBool := by
        simp only [ne_eq,Prod.ext_iff,not_and_or,Bool.decide_or,decide_not]
        fun_prop
      simpa only [Function.comp_def] using ht.comp hd
  exact .of_tidy (hf.tidy.optionGetDWithInput (ComputableTidilyInPolyTime.const 0))

@[fun_prop] theorem factorLeading_polytime : ComputableInPolyTime
    (fun p : List Nat × (Nat × Nat) => factorLeading p.1 p.2.1 p.2.2)
    ancestryEncoding gaussianEncoding := by
  unfold factorLeading
  simpa only [Function.comp_def] using differenceCoefficient_polytime.comp
    (show ComputableInPolyTime
      (fun p : List Nat × (Nat × Nat) => (p.1,(p.2,factorOrder p.1 p.2.1 p.2.2)))
      ancestryEncoding differenceEncoding by fun_prop)

@[fun_prop] theorem unary_sum_polytime : ComputableInPolyTime (fun xs : List Nat => xs.sum)
    (encList encUnary) encUnary := by
  have hrep : ComputableInPolyTime
      (fun xs : List Nat => xs.flatMap (fun n => List.replicate n true))
      (encList encUnary) (encList encBool) := by fun_prop
  have h := (ComputableInPolyTime.length_list encBool).comp hrep
  simpa [Function.comp_def,List.length_flatMap] using h


@[fun_prop] theorem commonOrder_polytime : ComputableInPolyTime
    (fun p : (List Nat × List Nat) × Nat => commonOrder p.1.1 p.1.2 p.2)
    compilerEncoding encUnary := by
  unfold commonOrder
  apply unary_sum_polytime.comp
  apply ComputableInPolyTime.mapWithInput (encA := encPair encUnary encUnary)
  · fun_prop
  · fun_prop

@[fun_prop] theorem commonLeading_polytime : ComputableInPolyTime
    (fun p : (List Nat × List Nat) × Nat => commonLeading p.1.1 p.1.2 p.2)
    compilerEncoding gaussianEncoding := by
  unfold commonLeading
  apply product_polytime.comp
  apply ComputableInPolyTime.mapWithInput (encA := encPair encUnary encUnary)
  · fun_prop
  · fun_prop

@[fun_prop] theorem residualOrder_polytime : ComputableInPolyTime
    (fun p : (List Nat × List Nat) × Nat => residualOrder p.1.1 p.1.2 p.2)
    compilerEncoding encUnary := by
  unfold residualOrder
  fun_prop

@[fun_prop] theorem recoveryScale_polytime : ComputableInPolyTime
    (fun p : (List Nat × List Nat) × Nat => recoveryScale p.1.1 p.1.2 p.2)
    compilerEncoding gaussianFractionEncoding := by
  unfold recoveryScale
  fun_prop

theorem extractionData_polytime : ComputableInPolyTime
    (fun p : (List Nat × List Nat) × Nat => extractionData p.1.1 p.1.2 p.2)
    compilerEncoding extractionEncoding := by
  unfold extractionData
  exact residualOrder_polytime.prod recoveryScale_polytime

/-- Every unary degree selector is bounded, even on arbitrary parent arrays. -/
theorem factorOrder_le (parents : List Nat) (k i : Nat) : factorOrder parents k i≤k+1 := by
  unfold factorOrder
  cases he : (List.range (k+2)).find? (fun d => decide (differenceCoefficient parents k i d≠(0,0))) with
  | none => simp
  | some d =>
    have hd := List.mem_range.mp (List.mem_of_find?_eq_some he)
    simp only [Option.getD_some]
    omega

theorem commonOrder_bound (pz pw : List Nat) (n : Nat) : commonOrder pz pw n≤n*n*(n+7) := by
  have hs (ks : List (Nat × Nat)) (hk : ∀ ki∈ks,ki.1<n) :
      (ks.map (fun ki => factorOrder pz ki.1 ki.2+factorOrder pw ki.1 ki.2)).sum≤ks.length*(2*n) := by
    induction ks with
    | nil => simp
    | cons ki ks ih =>
      have hki := hk ki List.mem_cons_self
      have hz := factorOrder_le pz ki.1 ki.2
      have hw := factorOrder_le pw ki.1 ki.2
      have ht := ih (fun u hu => hk u (List.mem_cons_of_mem ki hu))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      nlinarith
  have hb := hs (pairs n) (fun ki hki => (mem_pairs.mp hki).1)
  have he := congrArg (fun a : Nat => a*n) (pair_count n)
  unfold commonOrder
  nlinarith

theorem residualOrder_bound (pz pw : List Nat) (n : Nat) : residualOrder pz pw n≤n*n*(n+7) :=
  (Nat.sub_le _ _).trans (commonOrder_bound pz pw n)

#print axioms factorOrder_le
#print axioms commonOrder_bound
#print axioms residualOrder_bound

#print axioms factorOrder_polytime
#print axioms commonLeading_polytime
#print axioms extractionData_polytime
end SourceCountingReduction.EncodedCurrentTrailingRuntime
