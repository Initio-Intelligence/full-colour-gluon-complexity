import GluonHardness.ParentCoordinateRuntime
import GluonHardness.EncodedCurrentDenominator
import Complexity.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold

/-! Actual binary-integer denominator products, with bounded Gaussian accumulators. -/
namespace SourceCountingReduction.EncodedCurrentDenominatorRuntime
open Turing.MultiTapeTM EncodedCurrentDenominator ParentCoordinateRuntime
set_option maxHeartbeats 200000

@[fun_prop] theorem sub_polytime : ComputableInPolyTime
    (fun p : Gaussian × Gaussian => EncodedCurrentDenominator.sub p.1 p.2)
    (encPair gaussianEncoding gaussianEncoding) gaussianEncoding := by
  unfold EncodedCurrentDenominator.sub
  fun_prop
@[fun_prop] theorem conj_polytime : ComputableInPolyTime conj gaussianEncoding gaussianEncoding := by
  unfold conj
  fun_prop
@[fun_prop] theorem mul_polytime : ComputableInPolyTime
    (fun p : Gaussian × Gaussian => EncodedCurrentDenominator.mul p.1 p.2)
    (encPair gaussianEncoding gaussianEncoding) gaussianEncoding := by
  unfold EncodedCurrentDenominator.mul
  fun_prop
@[fun_prop] theorem normSq_polytime : ComputableInPolyTime normSq gaussianEncoding encIntBin := by
  unfold normSq
  fun_prop

def norm1 (z : Gaussian) : ℕ := z.1.natAbs+z.2.natAbs

theorem norm1_mul_le (z w : Gaussian) :
    norm1 (EncodedCurrentDenominator.mul z w)≤norm1 z*norm1 w := by
  have h₁ := Int.natAbs_sub_le (z.1*w.1) (z.2*w.2)
  have h₂ := Int.natAbs_add_le (z.1*w.2) (z.2*w.1)
  simp only [Int.natAbs_mul] at h₁ h₂
  dsimp [norm1,EncodedCurrentDenominator.mul]
  nlinarith

theorem norm1_size_mul (z w : Gaussian) :
    (norm1 (EncodedCurrentDenominator.mul z w)).size≤(norm1 z).size+(norm1 w).size :=
  (Nat.size_le_size (norm1_mul_le z w)).trans (Nat.size_mul_le _ _)

theorem encoded_length_le (z : Gaussian) :
    (gaussianEncoding z).length≤4*(norm1 z).size+5 := by
  have h₁ := Nat.size_le_size (Nat.le_add_right z.1.natAbs z.2.natAbs)
  have h₂ := Nat.size_le_size (Nat.le_add_left z.2.natAbs z.1.natAbs)
  simp only [gaussianEncoding,length_encPair,length_encIntBin]
  dsimp [norm1]
  omega

theorem norm1_size_le_encoded (z : Gaussian) :
    (norm1 z).size≤(gaussianEncoding z).length := by
  have h := Nat.size_add_le z.1.natAbs z.2.natAbs
  simp only [gaussianEncoding,length_encPair,length_encIntBin]
  exact h.trans (by omega)

theorem fold_size_bound (zs : List Gaussian) (z : Gaussian) (K : ℕ)
    (hK : ∀ w∈zs,(norm1 w).size≤K) :
    (norm1 (zs.foldl (fun acc w => EncodedCurrentDenominator.mul w acc) z)).size≤
      (norm1 z).size+zs.length*K := by
  induction zs generalizing z with
  | nil => simp
  | cons w zs ih =>
    have hw := hK w List.mem_cons_self
    have hs := ih (EncodedCurrentDenominator.mul w z) (fun u hu => hK u (List.mem_cons_of_mem _ hu))
    have hm := norm1_size_mul w z
    simp only [List.foldl_cons,List.length_cons]
    nlinarith

theorem fold_polytime : ComputableInPolyTime
    (fun zs : List Gaussian => zs.foldl (fun acc w => EncodedCurrentDenominator.mul w acc) (1,0))
    (encList gaussianEncoding) gaussianEncoding := by
  have hstep : ComputableInPolyTime
      (fun p : Gaussian × Gaussian => EncodedCurrentDenominator.mul p.2 p.1)
      (encPair gaussianEncoding gaussianEncoding) gaussianEncoding := by
    simpa only [Function.comp_def] using
      mul_polytime.comp ((ComputableInPolyTime.snd gaussianEncoding gaussianEncoding).prod
        (ComputableInPolyTime.fst gaussianEncoding gaussianEncoding))
  apply ComputableInPolyTime.of_tidy
  apply ComputableTidilyInPolyTime.foldl' (encA := gaussianEncoding)
    (list := fun zs : List Gaussian => zs) (init := fun _ => (1,0))
    (step := fun acc w => EncodedCurrentDenominator.mul w acc)
    (ComputableTidilyInPolyTime.id') (ComputableTidilyInPolyTime.const (1,0)) hstep.tidy
    (B := fun zs => 4*(1+(encList gaussianEncoding zs).length*(encList gaussianEncoding zs).length)+5)
  · exact ((PolyBounded.const 4).mul ((PolyBounded.const 1).add (PolyBounded.self.mul PolyBounded.self))).add (.const 5)
  · intro zs i hi
    have hs := fold_size_bound (zs.take i) (1,0) (encList gaussianEncoding zs).length (fun w hw =>
      (norm1_size_le_encoded w).trans (length_le_encList_of_mem gaussianEncoding (List.mem_of_mem_take hw)))
    have hl := (List.length_take_le' i zs).trans (length_le_length_encList gaussianEncoding zs)
    have hb := encoded_length_le ((zs.take i).foldl (fun acc w => EncodedCurrentDenominator.mul w acc) (1,0))
    have hn : (norm1 (1,0)).size=1 := by decide
    rw [hn] at hs
    nlinarith

@[fun_prop] theorem product_polytime : ComputableInPolyTime product
    (encList gaussianEncoding) gaussianEncoding := by
  have hr : ComputableInPolyTime (fun zs : List Gaussian => zs.reverse)
      (encList gaussianEncoding) (encList gaussianEncoding) := by fun_prop
  apply (fold_polytime.comp hr).of_enc_eq
  intro zs
  change gaussianEncoding (zs.foldr EncodedCurrentDenominator.mul (1,0))=
    gaussianEncoding (zs.reverse.foldl (fun acc w => EncodedCurrentDenominator.mul w acc) (1,0))
  rw [List.foldr_eq_foldl_reverse]

@[fun_prop] theorem pairs_polytime : ComputableInPolyTime pairs encUnary
    (encList (encPair encUnary encUnary)) := by
  unfold pairs
  fun_prop

abbrev factorEncoding := encPair (encPair (encPair parentEncoding parentEncoding) encIntBin)
  (encPair encUnary encUnary)

@[fun_prop] theorem outerFactor_polytime : ComputableInPolyTime
    (fun p : ((List ℕ × List ℕ) × ℤ) × (ℕ × ℕ) => outerFactor p.1.1.1 p.1.1.2 p.1.2 p.2)
    factorEncoding gaussianEncoding := by
  unfold outerFactor
  fun_prop

@[fun_prop] theorem outer_polytime : ComputableInPolyTime
    (fun p : (List ℕ × List ℕ) × (ℕ × ℤ) => outer p.1.1 p.1.2 p.2.1 p.2.2)
    legalityEncoding gaussianEncoding := by
  unfold outer
  apply product_polytime.comp
  apply ComputableInPolyTime.mapWithInput (encA := encPair encUnary encUnary)
  · fun_prop
  · simpa only [Function.comp_def] using outerFactor_polytime.comp (show ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × (ℕ × ℤ)) × (ℕ × ℕ) => ((p.1.1,p.1.2.2),p.2))
      (encPair legalityEncoding (encPair encUnary encUnary)) factorEncoding from by fun_prop)

@[fun_prop] theorem innerFactor_polytime : ComputableInPolyTime
    (fun p : (((List ℕ × List ℕ) × ℤ) × (ℕ × ℕ)) × ℤ =>
      innerFactor p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2 p.1.2)
    (encPair factorEncoding encIntBin) encIntBin := by
  unfold innerFactor EncodedParentCoordinates.sliceCoordinate
  fun_prop

@[fun_prop] theorem innerNumerator_polytime : ComputableInPolyTime
    (fun p : ((List ℕ × List ℕ) × (ℕ × ℤ)) × ℤ =>
      innerNumerator p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
    innerEncoding encIntBin := by
  unfold innerNumerator
  apply ComputableInPolyTime.intBin_prod.comp
  apply ComputableInPolyTime.mapWithInput (encA := encPair encUnary encUnary)
  · fun_prop
  · simpa only [Function.comp_def] using innerFactor_polytime.comp (show ComputableInPolyTime
      (fun p : (((List ℕ × List ℕ) × (ℕ × ℤ)) × ℤ) × (ℕ × ℕ) =>
        (((p.1.1.1,p.1.1.2.2),p.2),p.1.2))
      (encPair innerEncoding (encPair encUnary encUnary)) (encPair factorEncoding encIntBin) from by fun_prop)

@[fun_prop] theorem innerDenominator_polytime : ComputableInPolyTime innerDenominator
    encUnary encIntBin := by
  unfold innerDenominator
  fun_prop

abbrev fractionEncoding := encPair encIntBin encIntBin
abbrev gaussianFractionEncoding := encPair fractionEncoding fractionEncoding

@[fun_prop] theorem innerFraction_polytime : ComputableInPolyTime
    (fun p : ((List ℕ × List ℕ) × (ℕ × ℤ)) × ℤ =>
      innerFraction p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
    innerEncoding gaussianFractionEncoding := by
  unfold innerFraction
  fun_prop

@[fun_prop] theorem outerFraction_polytime : ComputableInPolyTime
    (fun p : (List ℕ × List ℕ) × (ℕ × ℤ) => outerFraction p.1.1 p.1.2 p.2.1 p.2.2)
    legalityEncoding gaussianFractionEncoding := by
  unfold outerFraction
  fun_prop

#print axioms outerFraction_polytime
#print axioms innerFraction_polytime

#print axioms product_polytime
end SourceCountingReduction.EncodedCurrentDenominatorRuntime
