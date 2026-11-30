import GluonHardness.EncodedCurrentTrailing
import GluonHardness.EncodedCurrentDenominatorSemantics
import GluonHardness.CurrentApproximation
import Mathlib.Algebra.Polynomial.Reverse

/-! Actual residual order, coefficient, and reconstruction scale of the finite compiler. -/
noncomputable section
namespace Color.EncodedCurrentTrailingSemantics
open EncodedCurrentTrailing EncodedCurrentDenominator EncodedParentCoordinates EncodedParentHierarchy
open EncodedSeedCoordinates EncodedCurrentDenominatorSemantics Polynomial SeedAngularCurrent
open scoped BigOperators

 def termPoly (ts : List (Int × Nat)) : ℂ[X] :=
  (ts.map (fun t => C (t.1 : ℂ)*Polynomial.X^t.2)).sum

 theorem termPoly_coeff (ts : List (Int × Nat)) (d : Nat) :
    (termCoefficient ts d : ℂ)=(termPoly ts).coeff d := by
  induction ts with
  | nil => simp [termCoefficient,termPoly]
  | cons t ts ih =>
    simp only [termCoefficient,termPoly,List.map_cons,List.sum_cons,Int.cast_add,coeff_add] at ih ⊢
    rw [ih]
    by_cases ht : t.2=d
    · simp [ht]
    · simp [ht,Ne.symm ht]

 def coordinatePoly (parents : List Nat) (a : Nat) : ℂ[X] :=
  termPoly (realTerms parents a)+C Complex.I*termPoly (imagTerms parents a)

 theorem coordinateCoefficient_correct (parents : List Nat) (a d : Nat) :
    realize (coordinateCoefficient parents a d)=(coordinatePoly parents a).coeff d := by
  simp only [coordinateCoefficient,realize,coordinatePoly,coeff_add,coeff_C_mul,termPoly_coeff]

 theorem termPoly_eval (ts : List (Int × Nat)) (u : ℂ) :
    (termPoly ts).eval u=(ts.map (fun t => (t.1 : ℂ)*u^t.2)).sum := by
  induction ts with
  | nil => simp [termPoly]
  | cons t ts ih => simpa only [termPoly,List.map_cons,List.sum_cons,eval_add,eval_mul,eval_C,
      eval_pow,eval_X] using congrArg ((t.1 : ℂ)*u^t.2+·) ih

 theorem coordinatePoly_eval (parents : List Nat) (a : Nat) (u : ℂ) :
    (coordinatePoly parents a).eval u=expanded parents (hardNat hardZ) u a a := by
  rw [coordinatePoly,eval_add,eval_mul,eval_C,termPoly_eval,termPoly_eval]
  simp only [realTerms,imagTerms,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
    pow_zero,mul_one,add_zero,List.map_map,Function.comp_def]
  have hf (i : Nat) :
      (((if ancestor parents a i<4 then (0,0) else (1,ancestor parents a i-3)) : Int × Nat).1 : ℂ)*
        u^(((if ancestor parents a i<4 then (0,0) else (1,ancestor parents a i-3)) : Int × Nat).2)=
      term u (ancestor parents a i) := by
    by_cases hi : ancestor parents a i<4 <;> simp [hi,term]
  simp_rw [hf]
  rw [← List.sum_toFinset _ List.nodup_range]
  have hr : (List.range a).toFinset=Finset.range a := by ext i; simp
  rw [hr]
  simp only [expanded,seed_hard]
  ring

 theorem coordinatePoly_native (parent : ∀ k,Fin 4 ⊕ Fin k) (n a : Nat) (ha : a<4+n) :
    coordinatePoly (parentList parent n) a=AngularHierarchy.coordinate hardZ parent (label a) := by
  apply Polynomial.funext
  intro u
  rw [coordinatePoly_eval,expanded_native _ _ _ n a ha,native_target]
  rfl

 theorem coordinatePoly_W (parent : ∀ k,Fin 4 ⊕ Fin k) (n a : Nat) (ha : a<4+n) :
    (coordinatePoly (parentList parent n) a).map (starRingEnd ℂ)=
      AngularHierarchy.coordinate hardW parent (label a) := by
  rw [coordinatePoly_native parent n a ha]
  have hc : ∀ k, (AngularHierarchy.softCoordinate hardZ parent k).map (starRingEnd ℂ)=
      AngularHierarchy.softCoordinate hardW parent k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rw [AngularHierarchy.softCoordinate,AngularHierarchy.softCoordinate]
      simp only [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X]
      congr 1
      cases parent k with
      | inl a => simp [hardW]
      | inr i => exact ih i.val i.isLt
  cases label a with
  | inl i => simp [AngularHierarchy.coordinate,hardW]
  | inr i => exact hc i

 def factorPoly (hard : Fin 4 → ℂ) (parent : ∀ k,Fin 4 ⊕ Fin k) (k i : Nat) : ℂ[X] :=
  AngularHierarchy.coordinate hard parent (label (4+k))-AngularHierarchy.coordinate hard parent (label i)

 theorem differenceCoefficient_correct (parent : ∀ k,Fin 4 ⊕ Fin k) (n k i d : Nat)
    (hk : k<n) (hi : i<4+k) :
    realize (differenceCoefficient (parentList parent n) k i d)=(factorPoly hardZ parent k i).coeff d := by
  simp only [differenceCoefficient,realize_sub,coordinateCoefficient_correct,
    coordinatePoly_native parent n (4+k) (by omega),coordinatePoly_native parent n i (by omega),
    factorPoly,coeff_sub]

 theorem differenceCoefficient_W (parent : ∀ k,Fin 4 ⊕ Fin k) (n k i d : Nat)
    (hk : k<n) (hi : i<4+k) :
    realize (conj (differenceCoefficient (parentList parent n) k i d))=(factorPoly hardW parent k i).coeff d := by
  rw [realize_conj,differenceCoefficient_correct parent n k i d hk hi]
  have hp : (factorPoly hardZ parent k i).map (starRingEnd ℂ)=factorPoly hardW parent k i := by
    unfold factorPoly
    rw [← coordinatePoly_native parent n (4+k) (by omega),← coordinatePoly_native parent n i (by omega),
      Polynomial.map_sub,coordinatePoly_W parent n (4+k) (by omega),coordinatePoly_W parent n i (by omega)]
  rw [← hp,coeff_map]
  rfl

 theorem factorPoly_difference (hard : Fin 4 → ℂ) (parent : ∀ k,Fin 4 ⊕ Fin k)
    (k i : Nat) (hi : i<4+k) :
    factorPoly hard parent k i=CurrentPolynomialEvolution.difference hard parent k ⟨i,hi⟩ := by
  unfold factorPoly CurrentPolynomialEvolution.difference
  rw [label_emitted,label_earlier k ⟨i,hi⟩]
  simp only [AngularHierarchy.coordinate]
  congr 1
  unfold PolynomialCurrentPath.earlierLabel
  cases finSumFinEquiv.symm (⟨i,hi⟩ : Fin (4+k)) <;> rfl

 theorem factorPoly_ne_zero (hard : Fin 4 → ℂ) (parent : ∀ k,Fin 4 ⊕ Fin k)
    (k i : Nat) (hi : i<4+k) : factorPoly hard parent k i≠0 := by
  rw [factorPoly_difference hard parent k i hi]
  exact AngularHierarchy.recursive_difference_ne_zero hard parent k (finSumFinEquiv.symm ⟨i,hi⟩)

 theorem factorPoly_degree (hard : Fin 4 → ℂ) (parent : ∀ k,Fin 4 ⊕ Fin k)
    (k i : Nat) (hi : i<4+k) : (factorPoly hard parent k i).natDegree=k+1 := by
  rw [factorPoly_difference hard parent k i hi]
  exact CurrentPolynomialEvolution.difference_degree hard parent k ⟨i,hi⟩

 theorem find_first (test : Nat → Bool) (bound d : Nat) (hd : d<bound)
    (ht : test d=true) (hp : ∀ i<d,test i=false) : (List.range bound).find? test=some d := by
  induction bound with
  | zero => omega
  | succ bound ih =>
    by_cases hdb : d<bound
    · simp [List.range_succ,List.find?_append,ih hdb]
    · have he : d=bound := by omega
      subst d
      have hn : (List.range bound).find? test=none := by
        apply List.find?_eq_none.mpr
        intro i hi
        simp [hp i (List.mem_range.mp hi)]
      simp [List.range_succ,List.find?_append,hn,ht]

 theorem realize_eq_zero (z : Gaussian) : realize z=0 ↔ z=(0,0) := by
  constructor
  · intro h
    apply realize_injective
    simpa [realize] using h
  · rintro rfl
    simp [realize]

 theorem factorOrder_of_coeff (parents : List Nat) (k i : Nat) (P : ℂ[X])
    (hP : P≠0) (hdeg : P.natDegree≤k+1)
    (hc : ∀ d,differenceCoefficient parents k i d=(0,0) ↔ P.coeff d=0) :
    factorOrder parents k i=P.natTrailingDegree := by
  have hd : P.natTrailingDegree<k+2 := lt_of_le_of_lt ((natTrailingDegree_le_natDegree P).trans hdeg) (by omega)
  have ht : decide (differenceCoefficient parents k i P.natTrailingDegree≠(0,0))=true := by
    simp only [decide_eq_true_eq,not_congr (hc P.natTrailingDegree)]
    exact coeff_natTrailingDegree_ne_zero.mpr hP
  have hp (j : Nat) (hj : j<P.natTrailingDegree) :
      decide (differenceCoefficient parents k i j≠(0,0))=false := by
    simp only [decide_eq_false_iff_not,not_not,hc]
    exact coeff_eq_zero_of_lt_natTrailingDegree hj
  rw [factorOrder,find_first _ _ _ hd ht hp]
  rfl

 theorem factorOrder_Z (parent : ∀ k,Fin 4 ⊕ Fin k) (n k i : Nat) (hk : k<n) (hi : i<4+k) :
    factorOrder (parentList parent n) k i=(factorPoly hardZ parent k i).natTrailingDegree := by
  apply factorOrder_of_coeff _ _ _ _ (factorPoly_ne_zero _ _ _ _ hi)
    (by rw [factorPoly_degree _ _ _ _ hi])
  intro d
  rw [← differenceCoefficient_correct parent n k i d hk hi,realize_eq_zero]

 theorem factorOrder_W (parent : ∀ k,Fin 4 ⊕ Fin k) (n k i : Nat) (hk : k<n) (hi : i<4+k) :
    factorOrder (parentList parent n) k i=(factorPoly hardW parent k i).natTrailingDegree := by
  apply factorOrder_of_coeff _ _ _ _ (factorPoly_ne_zero _ _ _ _ hi)
    (by rw [factorPoly_degree _ _ _ _ hi])
  intro d
  rw [← differenceCoefficient_W parent n k i d hk hi,realize_conj]
  simp only [star_eq_zero,realize_eq_zero]

 theorem factorLeading_Z (parent : ∀ k,Fin 4 ⊕ Fin k) (n k i : Nat) (hk : k<n) (hi : i<4+k) :
    realize (factorLeading (parentList parent n) k i)=(factorPoly hardZ parent k i).trailingCoeff := by
  rw [factorLeading,differenceCoefficient_correct parent n k i _ hk hi,factorOrder_Z parent n k i hk hi]
  rfl

 theorem factorLeading_W (parent : ∀ k,Fin 4 ⊕ Fin k) (n k i : Nat) (hk : k<n) (hi : i<4+k) :
    realize (conj (factorLeading (parentList parent n) k i))=(factorPoly hardW parent k i).trailingCoeff := by
  rw [factorLeading,differenceCoefficient_W parent n k i _ hk hi,factorOrder_W parent n k i hk hi]
  rfl

 def factorList (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat) : List ℂ[X] :=
  (pairs n).map (fun ki => factorPoly hardZ pz ki.1 ki.2*factorPoly hardW pw ki.1 ki.2)

 theorem commonDenominator_product (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat) :
    CurrentPolynomialEvolution.commonDenominator hardZ hardW pz pw n=(factorList pz pw n).prod := by
  apply Polynomial.funext
  intro u
  rw [← at_I_eq_outer,path_denominator_product,factorList,eval_list_prod]
  simp only [List.map_map,Function.comp_def,eval_mul,factorPoly,eval_sub,
    RealSliceCurrent.Zpath_at_I,RealSliceCurrent.Wpath_at_I,RealSliceCurrent.target]

 theorem factorList_ne_zero (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat) :
    ∀ P∈factorList pz pw n,P≠0 := by
  intro P hP
  obtain ⟨⟨k,i⟩,hki,rfl⟩ := List.mem_map.mp hP
  have hi := (mem_pairs.mp hki).2
  exact mul_ne_zero (factorPoly_ne_zero hardZ pz k i hi) (factorPoly_ne_zero hardW pw k i hi)

 theorem list_product_order (ps : List ℂ[X]) (hn : ∀ P∈ps,P≠0) :
    ps.prod.natTrailingDegree=(ps.map Polynomial.natTrailingDegree).sum := by
  induction ps with
  | nil => simp
  | cons P ps ih =>
    have hp : ps.prod≠0 := List.prod_ne_zero (by intro h; exact hn 0 (List.mem_cons_of_mem P h) rfl)
    simp only [List.prod_cons,List.map_cons,List.sum_cons]
    rw [natTrailingDegree_mul (hn P (by simp)) hp,ih (fun Q hQ => hn Q (by simp [hQ]))]

 theorem list_product_leading (ps : List ℂ[X]) :
    ps.prod.trailingCoeff=(ps.map Polynomial.trailingCoeff).prod := by
  induction ps with
  | nil => simp [trailingCoeff]
  | cons P ps ih => simp only [List.prod_cons,List.map_cons,trailingCoeff_mul,ih]

 theorem commonOrder_correct (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat) :
    commonOrder (parentList pz n) (parentList pw n) n=
      (CurrentPolynomialEvolution.commonDenominator hardZ hardW pz pw n).natTrailingDegree := by
  rw [commonDenominator_product,list_product_order _ (factorList_ne_zero pz pw n)]
  unfold commonOrder factorList
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨k,i⟩ hki
  obtain ⟨hk,hi⟩ := mem_pairs.mp hki
  rw [factorOrder_Z pz n k i hk hi,factorOrder_W pw n k i hk hi,
    natTrailingDegree_mul (factorPoly_ne_zero _ _ _ _ hi) (factorPoly_ne_zero _ _ _ _ hi)]

 theorem commonLeading_correct (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat) :
    realize (commonLeading (parentList pz n) (parentList pw n) n)=
      (CurrentPolynomialEvolution.commonDenominator hardZ hardW pz pw n).trailingCoeff := by
  rw [commonDenominator_product,list_product_leading,commonLeading,realize_product]
  unfold factorList
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.prod
  apply List.map_congr_left
  rintro ⟨k,i⟩ hki
  obtain ⟨hk,hi⟩ := mem_pairs.mp hki
  rw [realize_mul,factorLeading_Z pz n k i hk hi,factorLeading_W pw n k i hk hi,trailingCoeff_mul]

 theorem residualOrder_correct (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat) :
    residualOrder (parentList pz n) (parentList pw n) n=
      (CurrentSelectedDenominator.residualDenominator hardZ hardW pz pw n).natTrailingDegree := by
  rw [residualOrder,commonOrder_correct,CurrentSelectedDenominator.commonDenominator_factor,
    natTrailingDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero)
      (CurrentSelectedDenominator.residualDenominator_ne_zero hardZ hardW pz pw n),natTrailingDegree_X_pow]
  omega

 theorem residualLeading_correct (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat) :
    realize (commonLeading (parentList pz n) (parentList pw n) n)=
      (CurrentSelectedDenominator.residualDenominator hardZ hardW pz pw n).coeff
        (CurrentSelectedDenominator.residualDenominator hardZ hardW pz pw n).natTrailingDegree := by
  rw [commonLeading_correct,CurrentSelectedDenominator.commonDenominator_factor,trailingCoeff_mul]
  simp [trailingCoeff,natTrailingDegree_X_pow]

 theorem commonLeading_ne_zero (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat) :
    realize (commonLeading (parentList pz n) (parentList pw n) n)≠0 := by
  rw [residualLeading_correct]
  exact coeff_natTrailingDegree_ne_zero.mpr
    (CurrentSelectedDenominator.residualDenominator_ne_zero hardZ hardW pz pw n)

 theorem recoveryScale_correct (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat) :
    fractionValue (recoveryScale (parentList pz n) (parentList pw n) n)=
      (2 : ℂ)^n/(CurrentSelectedDenominator.residualDenominator hardZ hardW pz pw n).coeff
        (CurrentSelectedDenominator.residualDenominator hardZ hardW pz pw n).natTrailingDegree := by
  rw [← residualLeading_correct]
  let c := commonLeading (parentList pz n) (parentList pw n) n
  have hc : realize c≠0 := commonLeading_ne_zero pz pw n
  have hcs : star (realize c)≠0 := star_ne_zero.mpr hc
  change fractionValue (((List.replicate n (2 : Int)).prod*c.1,normSq c),
    (-(List.replicate n (2 : Int)).prod*c.2,normSq c))=(2 : ℂ)^n/realize c
  calc
    _ = (2 : ℂ)^n*star (realize c)/(normSq c : ℂ) := by
      simp only [fractionValue,List.prod_replicate,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
        Int.cast_neg,realize,star_add,star_mul,star_intCast,Complex.star_def,Complex.conj_I]
      ring
    _ = _ := by rw [realize_normSq]; field_simp [hc,hcs]

 theorem recoveryScale_valid (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat) :
    (recoveryScale (parentList pz n) (parentList pw n) n).1.2≠0 ∧
      (recoveryScale (parentList pz n) (parentList pw n) n).2.2≠0 := by
  have hc := commonLeading_ne_zero pz pw n
  have hn : (normSq (commonLeading (parentList pz n) (parentList pw n) n) : ℂ)≠0 := by
    rw [realize_normSq]
    exact mul_ne_zero hc (star_ne_zero.mpr hc)
  have hn' : normSq (commonLeading (parentList pz n) (parentList pw n) n)≠0 := by exact_mod_cast hn
  exact ⟨hn',hn'⟩

 theorem residualOrder_bound (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat) :
    residualOrder (parentList pz n) (parentList pw n) n≤2*(4+n)*n*(n+1) := by
  rw [residualOrder_correct]
  exact CurrentCoefficientExtraction.extraction_order_bound hardZ hardW pz pw n

/-- The compiled order and scale reproduce the actual recovery functional for
    arbitrary supplied values, including approximate/noisy samples. -/
 theorem recovery_functional (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat)
    (nodes values : Fin (CurrentInterpolation.sampleCount 4 n) → ℂ) :
    fractionValue (recoveryScale (parentList pz n) (parentList pw n) n)*
      (CurrentInterpolation.interpolatedNumerator hardZ hardW pz pw n nodes values).coeff
        (residualOrder (parentList pz n) (parentList pw n) n)=
      CurrentApproximation.recovered pz pw n nodes values := by
  rw [recoveryScale_correct,residualOrder_correct]
  rfl

#print axioms residualOrder_bound
#print axioms recovery_functional

#print axioms residualOrder_correct
#print axioms residualLeading_correct
#print axioms recoveryScale_correct
#print axioms recoveryScale_valid

#print axioms factorOrder_Z
#print axioms factorOrder_W
#print axioms factorLeading_Z
#print axioms factorLeading_W

#print axioms coordinatePoly_native
#print axioms coordinatePoly_W
#print axioms differenceCoefficient_correct
#print axioms differenceCoefficient_W
end Color.EncodedCurrentTrailingSemantics
