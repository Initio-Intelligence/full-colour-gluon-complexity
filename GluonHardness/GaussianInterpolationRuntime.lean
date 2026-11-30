import GluonHardness.IntegerCoefficientRuntime
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Gaussian rational coefficient recovery and evaluation at I. -/
namespace SourceCountingReduction.GaussianInterpolationRuntime
open Turing.MultiTapeTM Polynomial
open SourceCountingReduction.RationalInterpolationRuntime
open SourceCountingReduction.IntegerCoefficientRuntime
set_option maxHeartbeats 1000000
attribute [local fun_prop] coefficient_polytime

abbrev GaussianFraction := Fraction × Fraction
abbrev gaussianEncoding := encPair fractionEncoding fractionEncoding

noncomputable def complexValue (z : GaussianFraction) : ℂ :=
  (value z.1 : ℂ)+Complex.I*(value z.2 : ℂ)

def scale (a : ℤ) (r : Fraction) : Fraction := (a*r.1,r.2)

theorem scale_value (a : ℤ) (r : Fraction) : value (scale a r)=(a : ℚ)*value r := by
  simp only [value,scale,Int.cast_mul]
  ring

def powerReal (k : ℕ) : ℤ := if k%4=0 then 1 else if k%4=2 then -1 else 0
def powerImag (k : ℕ) : ℤ := if k%4=1 then 1 else if k%4=3 then -1 else 0

@[fun_prop] theorem scale_polytime :
    ComputableInPolyTime (fun p : ℤ × Fraction => scale p.1 p.2)
      (encPair encIntBin fractionEncoding) fractionEncoding := by unfold scale; fun_prop

@[fun_prop] theorem powerReal_polytime : ComputableInPolyTime powerReal encUnary encIntBin := by
  unfold powerReal
  fun_prop

@[fun_prop] theorem powerImag_polytime : ComputableInPolyTime powerImag encUnary encIntBin := by
  unfold powerImag
  fun_prop

def realAtI (samples : List Sample) : Fraction :=
  sumFractions ((List.range samples.length).map (fun k => scale (powerReal k) (coefficient k samples)))

def imagAtI (samples : List Sample) : Fraction :=
  sumFractions ((List.range samples.length).map (fun k => scale (powerImag k) (coefficient k samples)))

def rationalAtI (samples : List Sample) : GaussianFraction := (realAtI samples,imagAtI samples)

@[fun_prop] theorem realAtI_polytime :
    ComputableInPolyTime realAtI (encList sampleEncoding) fractionEncoding := by
  unfold realAtI
  fun_prop

@[fun_prop] theorem imagAtI_polytime :
    ComputableInPolyTime imagAtI (encList sampleEncoding) fractionEncoding := by
  unfold imagAtI
  fun_prop

theorem rationalAtI_polytime :
    ComputableInPolyTime rationalAtI (encList sampleEncoding) gaussianEncoding :=
  realAtI_polytime.prod imagAtI_polytime

def gaussianCoefficient (k : ℕ) (samples : List Sample × List Sample) : GaussianFraction :=
  (coefficient k samples.1,coefficient k samples.2)

theorem gaussianCoefficient_polytime :
    ComputableInPolyTime (fun p : ℕ × (List Sample × List Sample) => gaussianCoefficient p.1 p.2)
      (encPair encUnary (encPair (encList sampleEncoding) (encList sampleEncoding))) gaussianEncoding := by
  unfold gaussianCoefficient
  fun_prop

theorem power_correct (k : ℕ) :
    (powerReal k : ℂ)+Complex.I*(powerImag k : ℂ)=Complex.I^k := by
  have he : Complex.I^k=Complex.I^(k%4) := by
    calc
      _ = Complex.I^(k%4+4*(k/4)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul]; norm_num [Complex.I_sq]
  rw [he]
  have hlt : k%4<4 := Nat.mod_lt _ (by omega)
  interval_cases h : k%4 <;> norm_num [powerReal,powerImag,h,Complex.I_sq]

theorem realAtI_value (samples : List Sample) (hd : ∀ s ∈ samples, s.2.2 ≠ 0) :
    value (realAtI samples)=((List.range samples.length).map
      (fun k => (powerReal k : ℚ)*value (coefficient k samples))).sum := by
  rw [realAtI,sumFractions_correct]
  · simp only [List.map_map,Function.comp_def,scale_value]
  · intro r hr
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
    exact coefficient_den_ne_zero k samples hd

theorem imagAtI_value (samples : List Sample) (hd : ∀ s ∈ samples, s.2.2 ≠ 0) :
    value (imagAtI samples)=((List.range samples.length).map
      (fun k => (powerImag k : ℚ)*value (coefficient k samples))).sum := by
  rw [imagAtI,sumFractions_correct]
  · simp only [List.map_map,Function.comp_def,scale_value]
  · intro r hr
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
    exact coefficient_den_ne_zero k samples hd

theorem sum_cartesian (xs : List ℕ) (f g : ℕ → ℚ) :
    ((xs.map f).sum : ℂ)+Complex.I*((xs.map g).sum : ℂ)=
      (xs.map (fun k => (f k : ℂ)+Complex.I*(g k : ℂ))).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,Rat.cast_add]
    rw [← ih]
    ring

theorem rationalAtI_formula (samples : List Sample) (hd : ∀ s ∈ samples, s.2.2 ≠ 0) :
    complexValue (rationalAtI samples)=((List.range samples.length).map
      (fun k => (value (coefficient k samples) : ℂ)*Complex.I^k)).sum := by
  unfold complexValue rationalAtI
  rw [realAtI_value samples hd,imagAtI_value samples hd,sum_cartesian]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  simp only [Rat.cast_mul,Rat.cast_intCast]
  rw [← power_correct k]
  ring

theorem rationalAtI_correct (samples : List Sample)
    (hn : samples.Nodup) (hx : ∀ a ∈ samples, ∀ b ∈ samples, a.1=b.1 → a=b)
    (hd : ∀ s ∈ samples, s.2.2 ≠ 0)
    (P : ℚ[X]) (hdeg : P.natDegree < samples.length)
    (hv : ∀ s ∈ samples, P.eval (s.1 : ℚ)=value s.2) :
    complexValue (rationalAtI samples)=P.aeval Complex.I := by
  rw [rationalAtI_formula samples hd]
  have hg : P.degree < (samples.length : WithBot ℕ) :=
    lt_of_le_of_lt P.degree_le_natDegree (by exact_mod_cast hdeg)
  simp_rw [coefficient_correct _ samples hn hx hd P hg hv]
  rw [Polynomial.aeval_eq_sum_range' hdeg]
  simpa [List.toFinset_range, Algebra.smul_def] using
    (List.sum_toFinset (l := List.range samples.length)
      (fun k => (P.coeff k : ℂ)*Complex.I^k) List.nodup_range).symm

structure SamplesFor (samples : List Sample) (P : ℚ[X]) : Prop where
  nodup : samples.Nodup
  distinct : ∀ a ∈ samples, ∀ b ∈ samples, a.1=b.1 → a=b
  denominators : ∀ s ∈ samples, s.2.2 ≠ 0
  degree : P.natDegree < samples.length
  values : ∀ s ∈ samples, P.eval (s.1 : ℚ)=value s.2

theorem sumFractions_den_ne_zero (rs : List Fraction) (hd : ∀ r ∈ rs, r.2 ≠ 0) :
    (sumFractions rs).2 ≠ 0 := by
  apply List.prod_ne_zero
  intro h
  obtain ⟨r,hr,he⟩ := List.mem_map.mp h
  exact hd r hr he

theorem realAtI_den_ne_zero (samples : List Sample) (hd : ∀ s ∈ samples, s.2.2 ≠ 0) :
    (realAtI samples).2 ≠ 0 := by
  apply sumFractions_den_ne_zero
  intro r hr
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  exact coefficient_den_ne_zero k samples hd

theorem imagAtI_den_ne_zero (samples : List Sample) (hd : ∀ s ∈ samples, s.2.2 ≠ 0) :
    (imagAtI samples).2 ≠ 0 := by
  apply sumFractions_den_ne_zero
  intro r hr
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  exact coefficient_den_ne_zero k samples hd

def gaussianAtI (samples : List Sample × List Sample) : GaussianFraction :=
  (sumFractions [realAtI samples.1,scale (-1) (imagAtI samples.2)],
   sumFractions [imagAtI samples.1,realAtI samples.2])

theorem gaussianAtI_polytime :
    ComputableInPolyTime gaussianAtI
      (encPair (encList sampleEncoding) (encList sampleEncoding)) gaussianEncoding := by
  unfold gaussianAtI
  fun_prop

theorem gaussianAtI_formula (samples : List Sample × List Sample)
    (hd₁ : ∀ s ∈ samples.1, s.2.2 ≠ 0) (hd₂ : ∀ s ∈ samples.2, s.2.2 ≠ 0) :
    complexValue (gaussianAtI samples)=complexValue (rationalAtI samples.1)+
      Complex.I*complexValue (rationalAtI samples.2) := by
  have hr₁ := realAtI_den_ne_zero samples.1 hd₁
  have hi₁ := imagAtI_den_ne_zero samples.1 hd₁
  have hr₂ := realAtI_den_ne_zero samples.2 hd₂
  have hi₂ := imagAtI_den_ne_zero samples.2 hd₂
  unfold complexValue gaussianAtI rationalAtI
  rw [sumFractions_correct _ (by simp [scale,hr₁,hi₂]),
    sumFractions_correct _ (by simp [hi₁,hr₂])]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    scale_value,Rat.cast_add,Rat.cast_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem gaussianAtI_correct (samples : List Sample × List Sample) (P Q : ℚ[X])
    (hP : SamplesFor samples.1 P) (hQ : SamplesFor samples.2 Q) :
    complexValue (gaussianAtI samples)=P.aeval Complex.I+Complex.I*Q.aeval Complex.I := by
  rw [gaussianAtI_formula samples hP.denominators hQ.denominators,
    rationalAtI_correct samples.1 hP.nodup hP.distinct hP.denominators P hP.degree hP.values,
    rationalAtI_correct samples.2 hQ.nodup hQ.distinct hQ.denominators Q hQ.degree hQ.values]

theorem gaussianCoefficient_correct (k : ℕ) (samples : List Sample × List Sample) (P Q : ℚ[X])
    (hP : SamplesFor samples.1 P) (hQ : SamplesFor samples.2 Q) :
    complexValue (gaussianCoefficient k samples)=(P.coeff k : ℂ)+Complex.I*(Q.coeff k : ℂ) := by
  have hp : P.degree < (samples.1.length : WithBot ℕ) :=
    lt_of_le_of_lt P.degree_le_natDegree (by exact_mod_cast hP.degree)
  have hq : Q.degree < (samples.2.length : WithBot ℕ) :=
    lt_of_le_of_lt Q.degree_le_natDegree (by exact_mod_cast hQ.degree)
  unfold complexValue gaussianCoefficient
  rw [coefficient_correct k samples.1 hP.nodup hP.distinct hP.denominators P hp hP.values,
    coefficient_correct k samples.2 hQ.nodup hQ.distinct hQ.denominators Q hq hQ.values]

#print axioms rationalAtI_polytime
#print axioms gaussianCoefficient_polytime
#print axioms power_correct
#print axioms rationalAtI_correct
#print axioms gaussianAtI_polytime
#print axioms gaussianAtI_correct
#print axioms gaussianCoefficient_correct
end SourceCountingReduction.GaussianInterpolationRuntime
