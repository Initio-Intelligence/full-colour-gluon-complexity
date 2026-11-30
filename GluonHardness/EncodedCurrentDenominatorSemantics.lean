import GluonHardness.EncodedCurrentDenominator
import GluonHardness.EncodedSeedCoordinates

/-! Exact denominators of the actual inner and outer interpolation formulas. -/
noncomputable section
namespace Color.EncodedCurrentDenominatorSemantics
open EncodedCurrentDenominator EncodedParentCoordinates EncodedParentHierarchy EncodedSeedCoordinates
open Polynomial SeedAngularCurrent RealSliceCurrent
open scoped BigOperators

@[simp] theorem realize_sub (z w : Gaussian) : realize (EncodedCurrentDenominator.sub z w)=realize z-realize w := by
  simp only [realize,EncodedCurrentDenominator.sub,Int.cast_sub]
  ring
@[simp] theorem realize_conj (z : Gaussian) : realize (conj z)=star (realize z) := by
  simp [realize,conj]
@[simp] theorem realize_mul (z w : Gaussian) : realize (EncodedCurrentDenominator.mul z w)=realize z*realize w := by
  apply Complex.ext <;> norm_num [realize,EncodedCurrentDenominator.mul,Complex.mul_re,Complex.mul_im]

theorem realize_normSq (z : Gaussian) : (normSq z : ℂ)=realize z*star (realize z) := by
  apply Complex.ext <;> norm_num [realize,normSq,Complex.mul_re,Complex.mul_im]; ring

theorem realize_product (zs : List Gaussian) : realize (product zs)=(zs.map realize).prod := by
  induction zs with
  | nil => simp [product,realize]
  | cons z zs ih => simpa only [product,List.foldr_cons,realize_mul,List.map_cons,List.prod_cons] using congrArg (realize z*·) ih

theorem range_map_ofFn {α : Type*} (n : Nat) (f : Nat → α) :
    (List.range n).map f=List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp

theorem pair_product_succ (f : Nat × Nat → ℂ) (n : Nat) :
    ((pairs (n+1)).map f).prod=
      (∏ i : Fin (4+n), f (n,i.val))*((pairs n).map f).prod := by
  rw [pairs_succ,List.map_append,List.prod_append]
  simp only [List.map_map,Function.comp_def]
  rw [range_map_ofFn,List.prod_ofFn,mul_comm]

theorem path_denominator_product (Z W : PolynomialCurrentPath.Coordinates 4) (u : ℂ) (n : Nat) :
    (PolynomialCurrentPath.commonDenominator Z W n).eval u=
      ((pairs n).map (fun ki =>
        ((Z (label (4+ki.1))).eval u-(Z (label ki.2)).eval u)*
        ((W (label (4+ki.1))).eval u-(W (label ki.2)).eval u))).prod := by
  induction n with
  | zero => simp [PolynomialCurrentPath.commonDenominator,pairs]
  | succ n ih =>
    rw [PolynomialCurrentPath.commonDenominator,eval_mul,ih,pair_product_succ]
    congr 1
    simp only [CurrentDenominator.denominator,eval_mul,eval_prod,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp only [PolynomialCurrentPath.difference,eval_sub,label_emitted,label_earlier]

/-- The denominator at the continuation point is exactly the outer hierarchy denominator. -/
theorem at_I_eq_outer (pz pw : ∀ k, Fin 4 ⊕ Fin k) (x : ℂ) (n : Nat) :
    (PolynomialCurrentPath.commonDenominator (Zpath hardZ hardW pz pw x)
      (Wpath hardZ hardW pz pw x) n).eval Complex.I=
    (CurrentPolynomialEvolution.commonDenominator hardZ hardW pz pw n).eval x := by
  induction n with
  | zero => simp [PolynomialCurrentPath.commonDenominator,CurrentPolynomialEvolution.commonDenominator]
  | succ n ih =>
    simp only [PolynomialCurrentPath.commonDenominator,CurrentPolynomialEvolution.commonDenominator,
      eval_mul,CurrentDenominator.denominator,eval_prod,ih]
    congr 2 <;> apply Finset.prod_congr rfl <;> intro i _
    · simp only [PolynomialCurrentPath.difference,eval_sub,Zpath_at_I,target_earlier]
      simp only [CurrentPolynomialEvolution.difference,eval_sub,target,AngularHierarchy.coordinate,
        MetricCurrentEvolution.earlier]
    · simp only [PolynomialCurrentPath.difference,eval_sub,Wpath_at_I,target_earlier]
      simp only [CurrentPolynomialEvolution.difference,eval_sub,target,AngularHierarchy.coordinate,
        MetricCurrentEvolution.earlier]

 theorem outer_correct (pz pw : ∀ k, Fin 4 ⊕ Fin k) (n : Nat) (x : Int) :
    realize (outer (parentList pz n) (parentList pw n) n x)=
      (CurrentPolynomialEvolution.commonDenominator hardZ hardW pz pw n).eval (x : ℂ) := by
  rw [← at_I_eq_outer,path_denominator_product,outer,realize_product]
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.prod
  apply List.map_congr_left
  rintro ⟨k,i⟩ hki
  obtain ⟨hk,hi⟩ := mem_pairs.mp hki
  simp only [outerFactor,realize_mul,realize_sub,realize_conj,star_sub,Zpath_at_I,Wpath_at_I]
  rw [coordinate_native pz n (4+k) (by omega) x,coordinate_native pz n i (by omega) x,
    ← native_W pw n (4+k) (by omega) x,← native_W pw n i (by omega) x]
  rw [native_target,native_target,native_target,native_target]

theorem inner_factor_correct (pz pw : ∀ k, Fin 4 ⊕ Fin k) (n : Nat) (x s : Int)
    (k i : Nat) (hk : k<n) (hi : i<4+k) :
    (innerFactor (parentList pz n) (parentList pw n) x s (k,i) : ℂ)=
      4*(((Zpath hardZ hardW pz pw (x : ℂ)) (label (4+k))).eval (s : ℂ)-
         ((Zpath hardZ hardW pz pw (x : ℂ)) (label i)).eval (s : ℂ))*
        (((Wpath hardZ hardW pz pw (x : ℂ)) (label (4+k))).eval (s : ℂ)-
         ((Wpath hardZ hardW pz pw (x : ℂ)) (label i)).eval (s : ℂ)) := by
  rw [innerFactor,realize_normSq,realize_sub,
    slice_path pz pw n (4+k) (by omega) x s,slice_path pz pw n i (by omega) x s,
    Wpath_star,Wpath_star]
  simp only [star_sub,star_mul,star_ofNat]
  ring

theorem int_prod_cast (zs : List Int) : ((zs.prod : Int) : ℂ)=(zs.map (fun z : Int => (z : ℂ))).prod := by
  induction zs with
  | nil => simp
  | cons z zs ih => simp [ih]

theorem list_prod_scale {α : Type*} (zs : List α) (f : α → ℂ) (c : ℂ) :
    (zs.map (fun z => c*f z)).prod=c^zs.length*(zs.map f).prod := by
  induction zs with
  | nil => simp
  | cons z zs ih => simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ,ih]; ring

theorem inner_cleared (pz pw : ∀ k, Fin 4 ⊕ Fin k) (n : Nat) (x s : Int) :
    (innerNumerator (parentList pz n) (parentList pw n) n x s : ℂ)=
      (4 : ℂ)^(pairs n).length*
      (PolynomialCurrentPath.commonDenominator (Zpath hardZ hardW pz pw (x : ℂ))
        (Wpath hardZ hardW pz pw (x : ℂ)) n).eval (s : ℂ) := by
  rw [innerNumerator,int_prod_cast,List.map_map]
  have he : ((pairs n).map (fun ki => (innerFactor (parentList pz n) (parentList pw n) x s ki : ℂ)))=
      (pairs n).map (fun ki => (4 : ℂ)*
        ((((Zpath hardZ hardW pz pw (x : ℂ)) (label (4+ki.1))).eval (s : ℂ)-
          ((Zpath hardZ hardW pz pw (x : ℂ)) (label ki.2)).eval (s : ℂ))*
         (((Wpath hardZ hardW pz pw (x : ℂ)) (label (4+ki.1))).eval (s : ℂ)-
          ((Wpath hardZ hardW pz pw (x : ℂ)) (label ki.2)).eval (s : ℂ)))) := by
    apply List.map_congr_left
    rintro ⟨k,i⟩ hki
    have hh := mem_pairs.mp hki
    exact (inner_factor_correct pz pw n x s k i hh.1 hh.2).trans (by ring)
  simp only [Function.comp_def]
  rw [he,list_prod_scale,path_denominator_product]

theorem innerDenominator_cast (n : Nat) : (innerDenominator n : ℂ)=(4 : ℂ)^(pairs n).length := by
  simp [innerDenominator]

theorem inner_correct (pz pw : ∀ k, Fin 4 ⊕ Fin k) (n : Nat) (x s : Int) :
    (innerNumerator (parentList pz n) (parentList pw n) n x s : ℂ)/(innerDenominator n : ℂ)=
      (PolynomialCurrentPath.commonDenominator (Zpath hardZ hardW pz pw (x : ℂ))
        (Wpath hardZ hardW pz pw (x : ℂ)) n).eval (s : ℂ) := by
  rw [inner_cleared,innerDenominator_cast,mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))]

def fractionValue (z : GaussianFraction) : ℂ :=
  (z.1.1 : ℂ)/(z.1.2 : ℂ)+Complex.I*((z.2.1 : ℂ)/(z.2.2 : ℂ))

theorem innerFraction_correct (pz pw : ∀ k, Fin 4 ⊕ Fin k) (n : Nat) (x s : Int) :
    fractionValue (innerFraction (parentList pz n) (parentList pw n) n x s)=
      (PolynomialCurrentPath.commonDenominator (Zpath hardZ hardW pz pw (x : ℂ))
        (Wpath hardZ hardW pz pw (x : ℂ)) n).eval (s : ℂ) := by
  simpa only [fractionValue,innerFraction,Int.cast_zero,Int.cast_one,zero_div,mul_zero,add_zero] using
    inner_correct pz pw n x s

theorem outerFraction_correct (pz pw : ∀ k, Fin 4 ⊕ Fin k) (n : Nat) (x : Int) :
    fractionValue (outerFraction (parentList pz n) (parentList pw n) n x)=
      (CurrentPolynomialEvolution.commonDenominator hardZ hardW pz pw n).eval (x : ℂ) := by
  simpa only [fractionValue,outerFraction,Int.cast_one,div_one,realize] using outer_correct pz pw n x

theorem at_I_correct (pz pw : ∀ k, Fin 4 ⊕ Fin k) (n : Nat) (x : Int) :
    fractionValue (outerFraction (parentList pz n) (parentList pw n) n x)=
      (PolynomialCurrentPath.commonDenominator (Zpath hardZ hardW pz pw (x : ℂ))
        (Wpath hardZ hardW pz pw (x : ℂ)) n).eval Complex.I := by
  rw [outerFraction_correct,at_I_eq_outer]

theorem innerFraction_ne_zero (pz pw : ∀ k, Fin 4 ⊕ Fin k) (n : Nat) (x s : Int)
    (hl : innerLegal (parentList pz n) (parentList pw n) n x s=true) :
    fractionValue (innerFraction (parentList pz n) (parentList pw n) n x s)≠0 := by
  rw [innerFraction_correct]
  exact (PolynomialCurrentPath.commonDenominator_legal_iff _ _ _ _).mpr
    ((innerLegal_correct pz pw n x s).mp hl)

theorem outerFraction_ne_zero (pz pw : ∀ k, Fin 4 ⊕ Fin k) (n : Nat) (x : Int)
    (hl : outerLegal (parentList pz n) (parentList pw n) n x=true) :
    fractionValue (outerFraction (parentList pz n) (parentList pw n) n x)≠0 := by
  rw [at_I_correct]
  apply (PolynomialCurrentPath.commonDenominator_legal_iff _ _ _ _).mpr
  exact path_legal_at_I hardZ hardW pz pw (x : ℂ) n ((outerLegal_correct pz pw n x).mp hl)

#print axioms innerFraction_ne_zero
#print axioms outerFraction_ne_zero

#print axioms innerFraction_correct
#print axioms outerFraction_correct
#print axioms at_I_correct

#print axioms path_denominator_product
#print axioms at_I_eq_outer
#print axioms outer_correct
end Color.EncodedCurrentDenominatorSemantics
