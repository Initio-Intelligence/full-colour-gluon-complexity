import GluonHardness.EncodedParentHierarchy
import GluonHardness.RealSliceCurrent

/-! The finite integer coordinate compiler agrees with the actual seed hierarchy. -/
namespace EncodedSeedCoordinates
open EncodedParentCoordinates EncodedParentHierarchy Color
open scoped BigOperators

def realize (z : ℤ × ℤ) : ℂ := (z.1 : ℂ)+Complex.I*(z.2 : ℂ)

theorem realize_injective : Function.Injective realize := by
  intro z w h
  apply Prod.ext
  · have hh := congrArg Complex.re h
    simpa [realize] using hh
  · have hh := congrArg Complex.im h
    simpa [realize] using hh

theorem seed_hard (a : ℕ) : hardNat SeedAngularCurrent.hardZ a=
    (hardRe a : ℂ)+Complex.I*(hardIm a : ℂ) := by
  by_cases ha : a<4
  · interval_cases a <;> norm_num [hardNat,hardRe,hardIm,SeedAngularCurrent.hardZ]
  · simp [hardNat,ha,hardRe,hardIm,show a≠0 by omega,show a≠1 by omega,
      show a≠2 by omega,show a≠3 by omega]

theorem coordinate_expanded (parents : List ℕ) (a : ℕ) (x : ℤ) :
    realize (coordinate parents a x)=
      expanded parents (hardNat SeedAngularCurrent.hardZ) (x : ℂ) a a := by
  rw [coordinate,realize,realTerms_eval,imagTerms_eval]
  simp only [expanded,seed_hard,Int.cast_add,Int.cast_sum]
  have hs : (∑ i ∈ Finset.range a, ((term x (ancestor parents a i) : ℤ) : ℂ)) =
      ∑ i ∈ Finset.range a, term (x : ℂ) (ancestor parents a i) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : ancestor parents a i<4 <;> simp [term,hi]
  rw [hs]
  ring

theorem coordinate_native (parent : ∀ k,Fin 4 ⊕ Fin k) (n a : ℕ) (ha : a<4+n) (x : ℤ) :
    realize (coordinate (parentList parent n) a x)=native SeedAngularCurrent.hardZ parent (x : ℂ) a := by
  rw [coordinate_expanded,expanded_native _ _ _ n a ha]

theorem native_W (parent : ∀ k,Fin 4 ⊕ Fin k) (n a : ℕ) (ha : a<4+n) (x : ℤ) :
    native SeedAngularCurrent.hardW parent (x : ℂ) a=
      star (realize (coordinate (parentList parent n) a x)) := by
  rw [coordinate_native parent n a ha x,← expanded_native _ _ _ n a ha,
    ← expanded_native _ _ _ n a ha]
  have hh (b : ℕ) : hardNat SeedAngularCurrent.hardW b=star (hardNat SeedAngularCurrent.hardZ b) := by
    unfold hardNat
    split_ifs <;> simp [SeedAngularCurrent.hardW]
  simp only [expanded,hh,star_add,star_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : ancestor (parentList parent n) a i<4 <;> simp [term,hi]

 theorem native_earlier (hard : Fin 4 → ℂ) (parent : ∀ k,Fin 4 ⊕ Fin k)
    (x : ℂ) (k : ℕ) (i : Fin (4+k)) :
    native hard parent x i.val=MetricCurrentEvolution.earlier hard parent k x i := by
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  cases j with
  | inl j => simp [native,MetricCurrentEvolution.earlier,AngularHierarchy.earlierCoordinate]
  | inr j => simp [native,MetricCurrentEvolution.earlier,AngularHierarchy.earlierCoordinate,
      show ¬4+j.val<4 by omega]

 theorem native_emitted (hard : Fin 4 → ℂ) (parent : ∀ k,Fin 4 ⊕ Fin k)
    (x : ℂ) (k : ℕ) :
    native hard parent x (4+k)=MetricCurrentEvolution.emitted hard parent k x := by
  simp [native,MetricCurrentEvolution.emitted,show ¬4+k<4 by omega]

 theorem coordinate_neq (parent : ∀ k,Fin 4 ⊕ Fin k) (n a b : ℕ)
    (ha : a<4+n) (hb : b<4+n) (x : ℤ) :
    coordinate (parentList parent n) a x≠coordinate (parentList parent n) b x ↔
      native SeedAngularCurrent.hardZ parent (x : ℂ) a≠native SeedAngularCurrent.hardZ parent (x : ℂ) b := by
  rw [← coordinate_native parent n a ha x,← coordinate_native parent n b hb x]
  exact realize_injective.ne_iff.symm

 theorem coordinate_W_neq (parent : ∀ k,Fin 4 ⊕ Fin k) (n a b : ℕ)
    (ha : a<4+n) (hb : b<4+n) (x : ℤ) :
    coordinate (parentList parent n) a x≠coordinate (parentList parent n) b x ↔
      native SeedAngularCurrent.hardW parent (x : ℂ) a≠native SeedAngularCurrent.hardW parent (x : ℂ) b := by
  rw [native_W parent n a ha x,native_W parent n b hb x]
  exact (star_injective.comp realize_injective).ne_iff.symm

 theorem outerLegal_correct (parentZ parentW : ∀ k,Fin 4 ⊕ Fin k) (n : ℕ) (x : ℤ) :
    outerLegal (parentList parentZ n) (parentList parentW n) n x=true ↔
      MetricCurrentEvolution.Legal SeedAngularCurrent.hardZ SeedAngularCurrent.hardW
        parentZ parentW n (x : ℂ) := by
  simp only [outerLegal,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h k i
    have hh := h k.val k.isLt i.val i.isLt
    rw [coordinate_neq parentZ n (4+k.val) i.val (by omega) (by have := i.isLt; omega) x,
      coordinate_W_neq parentW n (4+k.val) i.val (by omega) (by have := i.isLt; omega) x,
      native_emitted,native_emitted,native_earlier _ _ _ k.val i,native_earlier _ _ _ k.val i] at hh
    exact ⟨sub_ne_zero.mpr hh.1,sub_ne_zero.mpr hh.2⟩
  · intro h k hk i hi
    have hh := h ⟨k,hk⟩ ⟨i,hi⟩
    rw [coordinate_neq parentZ n (4+k) i (by omega) (by omega) x,
      coordinate_W_neq parentW n (4+k) i (by omega) (by omega) x,
      native_emitted,native_emitted,native_earlier _ _ _ k ⟨i,hi⟩,native_earlier _ _ _ k ⟨i,hi⟩]
    exact ⟨sub_ne_zero.mp hh.1,sub_ne_zero.mp hh.2⟩

def label (a : ℕ) : Fin 4 ⊕ ℕ := if ha : a<4 then .inl ⟨a,ha⟩ else .inr (a-4)

theorem native_target (hard : Fin 4 → ℂ) (parent : ∀ k,Fin 4 ⊕ Fin k) (x : ℂ) (a : ℕ) :
    native hard parent x a=RealSliceCurrent.target hard parent x (label a) := by
  unfold native label
  split_ifs <;> simp [RealSliceCurrent.target,AngularHierarchy.coordinate]

theorem label_emitted (k : ℕ) : label (4+k)=.inr k := by
  simp [label,show ¬4+k<4 by omega]

theorem label_earlier (k : ℕ) (i : Fin (4+k)) : label i.val=PolynomialCurrentPath.earlierLabel i := by
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  cases j with
  | inl j => simp [label,PolynomialCurrentPath.earlierLabel]
  | inr j => simp [label,PolynomialCurrentPath.earlierLabel,show ¬4+j.val<4 by omega]

theorem slice_realize (parentsZ parentsW : List ℕ) (a : ℕ) (x s : ℤ) :
    realize (sliceCoordinate parentsZ parentsW a x s)=
      2*(RealSliceCoordinates.path (realize (coordinate parentsZ a x))
        (star (realize (coordinate parentsW a x)))).eval (s : ℂ) := by
  unfold sliceCoordinate
  generalize hz : coordinate parentsZ a x=z
  generalize hv : coordinate parentsW a x=v
  rcases z with ⟨zr,zi⟩
  rcases v with ⟨vr,vi⟩
  apply Complex.ext <;>
    norm_num [realize,RealSliceCoordinates.path,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X,Complex.div_re,Complex.div_im] <;> ring

theorem slice_path (parentZ parentW : ∀ k,Fin 4 ⊕ Fin k) (n a : ℕ)
    (ha : a<4+n) (x s : ℤ) :
    realize (sliceCoordinate (parentList parentZ n) (parentList parentW n) a x s)=
      2*(RealSliceCurrent.Zpath SeedAngularCurrent.hardZ SeedAngularCurrent.hardW
        parentZ parentW (x : ℂ) (label a)).eval (s : ℂ) := by
  rw [slice_realize,← native_W parentW n a ha x,coordinate_native parentZ n a ha x,
    native_target,native_target]
  rfl

theorem slice_neq (parentZ parentW : ∀ k,Fin 4 ⊕ Fin k) (n a b : ℕ)
    (ha : a<4+n) (hb : b<4+n) (x s : ℤ) :
    sliceCoordinate (parentList parentZ n) (parentList parentW n) a x s≠
      sliceCoordinate (parentList parentZ n) (parentList parentW n) b x s ↔
    (RealSliceCurrent.Zpath SeedAngularCurrent.hardZ SeedAngularCurrent.hardW
      parentZ parentW (x : ℂ) (label a)).eval (s : ℂ)≠
    (RealSliceCurrent.Zpath SeedAngularCurrent.hardZ SeedAngularCurrent.hardW
      parentZ parentW (x : ℂ) (label b)).eval (s : ℂ) := by
  rw [← realize_injective.ne_iff,slice_path parentZ parentW n a ha x s,
    slice_path parentZ parentW n b hb x s]
  exact not_congr (mul_right_inj' (by norm_num : (2 : ℂ)≠0))

 theorem Wpath_star (parentZ parentW : ∀ k,Fin 4 ⊕ Fin k) (x s : ℤ) (a : Fin 4 ⊕ ℕ) :
    (RealSliceCurrent.Wpath SeedAngularCurrent.hardZ SeedAngularCurrent.hardW
      parentZ parentW (x : ℂ) a).eval (s : ℂ)=
    star ((RealSliceCurrent.Zpath SeedAngularCurrent.hardZ SeedAngularCurrent.hardW
      parentZ parentW (x : ℂ) a).eval (s : ℂ)) := by
  exact RealSliceCoordinates.path_real_conjugate _ _ (s : ℝ)

 theorem innerLegal_correct (parentZ parentW : ∀ k,Fin 4 ⊕ Fin k) (n : ℕ) (x s : ℤ) :
    innerLegal (parentList parentZ n) (parentList parentW n) n x s=true ↔
      PolynomialCurrentPath.Legal
        (RealSliceCurrent.Zpath SeedAngularCurrent.hardZ SeedAngularCurrent.hardW parentZ parentW (x : ℂ))
        (RealSliceCurrent.Wpath SeedAngularCurrent.hardZ SeedAngularCurrent.hardW parentZ parentW (x : ℂ))
        n (s : ℂ) := by
  simp only [innerLegal,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro h k i
    have hh := (slice_neq parentZ parentW n (4+k.val) i.val (by omega)
      (by have := i.isLt; omega) x s).mp (h k.val k.isLt i.val i.isLt)
    rw [label_emitted,label_earlier k.val i] at hh
    change _≠0 ∧ _≠0
    simp only [PolynomialCurrentPath.difference,Polynomial.eval_sub]
    refine ⟨sub_ne_zero.mpr hh,?_⟩
    rw [Wpath_star,Wpath_star]
    exact sub_ne_zero.mpr (star_injective.ne hh)
  · intro h k hk i hi
    apply (slice_neq parentZ parentW n (4+k) i (by omega) (by omega) x s).mpr
    rw [label_emitted,label_earlier k ⟨i,hi⟩]
    apply sub_ne_zero.mp
    simpa only [PolynomialCurrentPath.difference,Polynomial.eval_sub] using (h ⟨k,hk⟩ ⟨i,hi⟩).1

#print axioms innerLegal_correct
#print axioms outerLegal_correct
#print axioms coordinate_native
end EncodedSeedCoordinates
