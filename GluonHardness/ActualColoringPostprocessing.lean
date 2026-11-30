import GluonHardness.ActualHistogramRecovery
import GluonHardness.EncodedColoringRounding

namespace SourceCountingReduction.ActualColoringPostprocessing
open RationalInterpolationRuntime EncodedHistogramEnumeration

def queryVertices (m i : Nat) : Nat := (m*(i+1))*6

def scaleSample (m i : Nat) (y : Fraction) : Fraction :=
  let v := queryVertices m i
  (power 2 (6*m*(i+1))*power 8 v*y.1,(power 3 v*power 2 (v/2))*y.2)

def scaledSamples (m : Nat) (ys : List Fraction) : List Fraction :=
  ((List.range ys.length).zip ys).map (fun a => scaleSample m a.1 a.2)

def tensorValue (m : Nat) (ys : List Fraction) : Fraction :=
  ActualHistogramRecovery.recover m (scaledSamples m ys)

def recover (m v : Nat) (ys : List Fraction) : Int :=
  EncodedColoringRounding.finalCount m v (tensorValue m ys)

theorem scaleSample_valid (m i : Nat) (y : Fraction) (hy : y.2≠0) : (scaleSample m i y).2≠0 := by
  simp only [scaleSample,power,List.prod_replicate]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))) hy

theorem scaleSample_value (m i : Nat) (y : Fraction) :
    value (scaleSample m i y)=
      (2 : Rat)^(6*m*(i+1))*((8 : Rat)^queryVertices m i /
        ((3 : Rat)^queryVertices m i*(2 : Rat)^(queryVertices m i/2)))*value y := by
  simp only [value,scaleSample,power,List.prod_replicate,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  ring

theorem scaledSamples_valid (m : Nat) (ys : List Fraction) (hy : ∀ y∈ys,y.2≠0) :
    ∀ z∈scaledSamples m ys,z.2≠0 := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  exact scaleSample_valid _ _ _ (hy _ (List.of_mem_zip ha).2)

theorem tensorValue_valid (m : Nat) (ys : List Fraction) (hy : ∀ y∈ys,y.2≠0) :
    (tensorValue m ys).2≠0 := ActualHistogramRecovery.recover_valid _ _ (scaledSamples_valid m ys hy)

theorem scaledSamples_ofFn (m n : Nat) (ys : Fin n → Fraction) :
    scaledSamples m (List.ofFn ys)=List.ofFn (fun i => scaleSample m i.val (ys i)) := by
  unfold scaledSamples
  rw [List.length_ofFn]
  have he : (List.range n).zip (List.ofFn ys)=List.ofFn (fun i : Fin n => (i.val,ys i)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [he,List.map_ofFn]
  rfl

#print axioms scaleSample_value
#print axioms tensorValue_valid
#print axioms scaledSamples_ofFn
end SourceCountingReduction.ActualColoringPostprocessing
