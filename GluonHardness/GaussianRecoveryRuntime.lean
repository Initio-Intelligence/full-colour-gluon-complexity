import GluonHardness.GaussianInterpolationRuntime

/-! Explicit Gaussian fraction division and sampled rational-function recovery. -/
namespace SourceCountingReduction.GaussianRecoveryRuntime
open Turing.MultiTapeTM Polynomial
open SourceCountingReduction.RationalInterpolationRuntime
open SourceCountingReduction.IntegerCoefficientRuntime
open SourceCountingReduction.GaussianInterpolationRuntime
set_option maxHeartbeats 1000000

def mulFraction (a b : Fraction) : Fraction := (a.1*b.1,a.2*b.2)
def divFraction (a b : Fraction) : Fraction := (a.1*b.2,a.2*b.1)
def addFraction (a b : Fraction) : Fraction := (a.1*b.2+b.1*a.2,a.2*b.2)
def subFraction (a b : Fraction) : Fraction := (a.1*b.2-b.1*a.2,a.2*b.2)

@[fun_prop] theorem mulFraction_polytime :
    ComputableInPolyTime (fun p : Fraction × Fraction => mulFraction p.1 p.2)
      (encPair fractionEncoding fractionEncoding) fractionEncoding := by
  unfold mulFraction
  fun_prop

@[fun_prop] theorem divFraction_polytime :
    ComputableInPolyTime (fun p : Fraction × Fraction => divFraction p.1 p.2)
      (encPair fractionEncoding fractionEncoding) fractionEncoding := by
  unfold divFraction
  fun_prop

@[fun_prop] theorem addFraction_polytime :
    ComputableInPolyTime (fun p : Fraction × Fraction => addFraction p.1 p.2)
      (encPair fractionEncoding fractionEncoding) fractionEncoding := by
  unfold addFraction
  fun_prop

@[fun_prop] theorem subFraction_polytime :
    ComputableInPolyTime (fun p : Fraction × Fraction => subFraction p.1 p.2)
      (encPair fractionEncoding fractionEncoding) fractionEncoding := by
  unfold subFraction
  fun_prop

theorem mulFraction_value (a b : Fraction) : value (mulFraction a b)=value a*value b := by
  simp only [value,mulFraction,Int.cast_mul]
  ring

theorem divFraction_value (a b : Fraction) : value (divFraction a b)=value a/value b := by
  simp only [value,divFraction,Int.cast_mul]
  simp [div_div_eq_mul_div, mul_div_mul_comm]
  ring

theorem addFraction_value (a b : Fraction) (ha : a.2≠0) (hb : b.2≠0) :
    value (addFraction a b)=value a+value b := by
  have ha' : (a.2 : ℚ)≠0 := by exact_mod_cast ha
  have hb' : (b.2 : ℚ)≠0 := by exact_mod_cast hb
  simp only [value,addFraction,Int.cast_mul,Int.cast_add]
  field_simp

theorem subFraction_value (a b : Fraction) (ha : a.2≠0) (hb : b.2≠0) :
    value (subFraction a b)=value a-value b := by
  have ha' : (a.2 : ℚ)≠0 := by exact_mod_cast ha
  have hb' : (b.2 : ℚ)≠0 := by exact_mod_cast hb
  simp only [value,subFraction,Int.cast_mul,Int.cast_sub]
  field_simp

def Valid (z : GaussianFraction) : Prop := z.1.2≠0 ∧ z.2.2≠0

def normFraction (z : GaussianFraction) : Fraction :=
  addFraction (mulFraction z.1 z.1) (mulFraction z.2 z.2)

def divide (z w : GaussianFraction) : GaussianFraction :=
  (divFraction (addFraction (mulFraction z.1 w.1) (mulFraction z.2 w.2)) (normFraction w),
   divFraction (subFraction (mulFraction z.2 w.1) (mulFraction z.1 w.2)) (normFraction w))

@[fun_prop] theorem normFraction_polytime :
    ComputableInPolyTime normFraction gaussianEncoding fractionEncoding := by
  unfold normFraction
  fun_prop

@[fun_prop] theorem divide_polytime :
    ComputableInPolyTime (fun p : GaussianFraction × GaussianFraction => divide p.1 p.2)
      (encPair gaussianEncoding gaussianEncoding) gaussianEncoding := by
  unfold divide
  fun_prop

theorem normFraction_value (w : GaussianFraction) (hw : Valid w) :
    value (normFraction w)=value w.1^2+value w.2^2 := by
  rw [normFraction,addFraction_value _ _ (mul_ne_zero hw.1 hw.1) (mul_ne_zero hw.2 hw.2),
    mulFraction_value,mulFraction_value]
  ring

theorem divide_formula (z w : GaussianFraction) (hz : Valid z) (hw : Valid w) :
    complexValue (divide z w)=
      (((value z.1*value w.1+value z.2*value w.2)/(value w.1^2+value w.2^2) : ℚ) : ℂ)+
      Complex.I*(((value z.2*value w.1-value z.1*value w.2)/(value w.1^2+value w.2^2) : ℚ) : ℂ) := by
  unfold complexValue divide
  rw [divFraction_value,divFraction_value,
    addFraction_value _ _ (mul_ne_zero hz.1 hw.1) (mul_ne_zero hz.2 hw.2),
    subFraction_value _ _ (mul_ne_zero hz.2 hw.1) (mul_ne_zero hz.1 hw.2),
    normFraction_value w hw]
  simp only [mulFraction_value]

theorem norm_ne_zero (w : GaussianFraction) (h : complexValue w≠0) :
    value w.1^2+value w.2^2≠0 := by
  intro he
  have hr : value w.1=0 := by nlinarith [sq_nonneg (value w.2)]
  have hi : value w.2=0 := by nlinarith [sq_nonneg (value w.1)]
  apply h
  simp [complexValue,hr,hi]

theorem divide_correct (z w : GaussianFraction) (hz : Valid z) (hw : Valid w)
    (h : complexValue w≠0) : complexValue (divide z w)=complexValue z/complexValue w := by
  rw [divide_formula z w hz hw]
  have hn : ((value w.1^2+value w.2^2 : ℚ) : ℂ)≠0 := by
    exact_mod_cast norm_ne_zero w h
  apply (eq_div_iff h).2
  unfold complexValue
  push_cast
  push_cast at hn
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem divide_valid (z w : GaussianFraction) (hz : Valid z) (hw : Valid w)
    (h : complexValue w≠0) : Valid (divide z w) := by
  have hn : (normFraction w).1≠0 := by
    intro he
    have hv : value (normFraction w)=0 := by simp [value,he]
    rw [normFraction_value w hw] at hv
    exact norm_ne_zero w h hv
  constructor
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hz.1 hw.1) (mul_ne_zero hz.2 hw.2)) hn
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hz.2 hw.1) (mul_ne_zero hz.1 hw.2)) hn

abbrev GaussianSamples := List Sample × List Sample
abbrev gaussianSamplesEncoding := encPair (encList sampleEncoding) (encList sampleEncoding)
abbrev QuotientSamples := GaussianSamples × GaussianSamples
abbrev quotientSamplesEncoding := encPair gaussianSamplesEncoding gaussianSamplesEncoding

theorem gaussianAtI_valid (samples : GaussianSamples)
    (hr : ∀ s ∈ samples.1, s.2.2≠0) (hi : ∀ s ∈ samples.2, s.2.2≠0) :
    Valid (gaussianAtI samples) := by
  have hr₁ := realAtI_den_ne_zero samples.1 hr
  have hi₁ := imagAtI_den_ne_zero samples.1 hr
  have hr₂ := realAtI_den_ne_zero samples.2 hi
  have hi₂ := imagAtI_den_ne_zero samples.2 hi
  constructor <;> apply sumFractions_den_ne_zero
  · simp [scale,hr₁,hi₂]
  · simp [hi₁,hr₂]

def recoverAtI (samples : QuotientSamples) : GaussianFraction :=
  divide (gaussianAtI samples.1) (gaussianAtI samples.2)

attribute [local fun_prop] gaussianAtI_polytime gaussianCoefficient_polytime

@[fun_prop] theorem recoverAtI_polytime :
    ComputableInPolyTime recoverAtI quotientSamplesEncoding gaussianEncoding := by
  unfold recoverAtI
  fun_prop

theorem recoverAtI_correct (samples : QuotientSamples) (P Q U V : ℚ[X])
    (hP : SamplesFor samples.1.1 P) (hQ : SamplesFor samples.1.2 Q)
    (hU : SamplesFor samples.2.1 U) (hV : SamplesFor samples.2.2 V)
    (hD : U.aeval Complex.I+Complex.I*V.aeval Complex.I≠0) :
    complexValue (recoverAtI samples)=
      (P.aeval Complex.I+Complex.I*Q.aeval Complex.I)/
      (U.aeval Complex.I+Complex.I*V.aeval Complex.I) := by
  have hn := gaussianAtI_correct samples.1 P Q hP hQ
  have hd := gaussianAtI_correct samples.2 U V hU hV
  rw [recoverAtI,divide_correct _ _
    (gaussianAtI_valid samples.1 hP.denominators hQ.denominators)
    (gaussianAtI_valid samples.2 hU.denominators hV.denominators)
    (by rwa [hd]),hn,hd]

theorem recoverAtI_valid (samples : QuotientSamples)
    (h₁ : ∀ s ∈ samples.1.1, s.2.2≠0) (h₂ : ∀ s ∈ samples.1.2, s.2.2≠0)
    (h₃ : ∀ s ∈ samples.2.1, s.2.2≠0) (h₄ : ∀ s ∈ samples.2.2, s.2.2≠0)
    (hD : complexValue (gaussianAtI samples.2)≠0) : Valid (recoverAtI samples) :=
  divide_valid _ _ (gaussianAtI_valid _ h₁ h₂) (gaussianAtI_valid _ h₃ h₄) hD

abbrev RecoveryRow := ℤ × QuotientSamples
abbrev recoveryRowEncoding := encPair encIntBin quotientSamplesEncoding

def recoveredSamples (rows : List RecoveryRow) : GaussianSamples :=
  (rows.map (fun r => (r.1,(recoverAtI r.2).1)),
   rows.map (fun r => (r.1,(recoverAtI r.2).2)))

def twoStageCoefficient (k : ℕ) (rows : List RecoveryRow) : GaussianFraction :=
  gaussianCoefficient k (recoveredSamples rows)

@[fun_prop] theorem recoveredSamples_polytime :
    ComputableInPolyTime recoveredSamples (encList recoveryRowEncoding) gaussianSamplesEncoding := by
  unfold recoveredSamples
  fun_prop

theorem twoStageCoefficient_polytime :
    ComputableInPolyTime (fun p : ℕ × List RecoveryRow => twoStageCoefficient p.1 p.2)
      (encPair encUnary (encList recoveryRowEncoding)) gaussianEncoding := by
  unfold twoStageCoefficient
  fun_prop

theorem complexValue_components (z : GaussianFraction) (a b : ℚ)
    (h : complexValue z=(a : ℂ)+Complex.I*(b : ℂ)) : value z.1=a ∧ value z.2=b := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [complexValue] at hr hi
  exact ⟨by exact_mod_cast hr,by exact_mod_cast hi⟩

theorem recoveredSamples_correct (rows : List RecoveryRow) (P Q : ℚ[X])
    (hn : (rows.map Prod.fst).Nodup)
    (hp : P.natDegree<rows.length) (hq : Q.natDegree<rows.length)
    (hvalid : ∀ r ∈ rows, Valid (recoverAtI r.2))
    (hv : ∀ r ∈ rows, complexValue (recoverAtI r.2)=
      ((P.eval (r.1 : ℚ) : ℚ) : ℂ)+Complex.I*((Q.eval (r.1 : ℚ) : ℚ) : ℂ)) :
    SamplesFor (recoveredSamples rows).1 P ∧ SamplesFor (recoveredSamples rows).2 Q := by
  have hcomp : ∀ r ∈ rows, value (recoverAtI r.2).1=P.eval (r.1 : ℚ) ∧
      value (recoverAtI r.2).2=Q.eval (r.1 : ℚ) := by
    intro r hr
    exact complexValue_components _ _ _ (hv r hr)
  have hd : ∀ a ∈ rows, ∀ b ∈ rows, a.1=b.1 → a=b := by
    exact List.inj_on_of_nodup_map hn
  have hrows : rows.Nodup := List.Nodup.of_map Prod.fst hn
  constructor
  · constructor
    · exact List.Nodup.map_on (fun a ha b hb he => hd a ha b hb (congrArg (fun s : Sample => s.1) he)) hrows
    · intro a ha b hb he
      obtain ⟨ra,hra,rfl⟩ := List.mem_map.mp ha
      obtain ⟨rb,hrb,rfl⟩ := List.mem_map.mp hb
      have heq := hd ra hra rb hrb he
      subst rb
      rfl
    · intro s hs
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
      exact (hvalid r hr).1
    · simpa [recoveredSamples] using hp
    · intro s hs
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
      exact (hcomp r hr).1.symm
  · constructor
    · exact List.Nodup.map_on (fun a ha b hb he => hd a ha b hb (congrArg (fun s : Sample => s.1) he)) hrows
    · intro a ha b hb he
      obtain ⟨ra,hra,rfl⟩ := List.mem_map.mp ha
      obtain ⟨rb,hrb,rfl⟩ := List.mem_map.mp hb
      have heq := hd ra hra rb hrb he
      subst rb
      rfl
    · intro s hs
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
      exact (hvalid r hr).2
    · simpa [recoveredSamples] using hq
    · intro s hs
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
      exact (hcomp r hr).2.symm

theorem twoStageCoefficient_correct (k : ℕ) (rows : List RecoveryRow) (P Q : ℚ[X])
    (hn : (rows.map Prod.fst).Nodup)
    (hp : P.natDegree<rows.length) (hq : Q.natDegree<rows.length)
    (hvalid : ∀ r ∈ rows, Valid (recoverAtI r.2))
    (hv : ∀ r ∈ rows, complexValue (recoverAtI r.2)=
      ((P.eval (r.1 : ℚ) : ℚ) : ℂ)+Complex.I*((Q.eval (r.1 : ℚ) : ℚ) : ℂ)) :
    complexValue (twoStageCoefficient k rows)=(P.coeff k : ℂ)+Complex.I*(Q.coeff k : ℂ) := by
  obtain ⟨hP,hQ⟩ := recoveredSamples_correct rows P Q hn hp hq hvalid hv
  exact gaussianCoefficient_correct k _ P Q hP hQ

/-- A semantic input contract for a sampled Gaussian rational function at I.
The numerator and denominator polynomials are witnesses, not supplied algorithms. -/
def QuotientSamplesFor (samples : QuotientSamples) (target : ℂ) : Prop :=
  ∃ P Q U V : ℚ[X], SamplesFor samples.1.1 P ∧ SamplesFor samples.1.2 Q ∧
    SamplesFor samples.2.1 U ∧ SamplesFor samples.2.2 V ∧
    U.aeval Complex.I+Complex.I*V.aeval Complex.I≠0 ∧
    (P.aeval Complex.I+Complex.I*Q.aeval Complex.I)/
      (U.aeval Complex.I+Complex.I*V.aeval Complex.I)=target

theorem recoverAtI_spec (samples : QuotientSamples) (target : ℂ)
    (hs : QuotientSamplesFor samples target) :
    Valid (recoverAtI samples) ∧ complexValue (recoverAtI samples)=target := by
  obtain ⟨P,Q,U,V,hP,hQ,hU,hV,hd,he⟩ := hs
  constructor
  · apply recoverAtI_valid samples hP.denominators hQ.denominators hU.denominators hV.denominators
    rwa [gaussianAtI_correct samples.2 U V hU hV]
  · rw [recoverAtI_correct samples P Q U V hP hQ hU hV hd,he]

theorem twoStageCoefficient_from_samples (k : ℕ) (rows : List RecoveryRow) (P Q : ℚ[X])
    (hn : (rows.map Prod.fst).Nodup)
    (hp : P.natDegree<rows.length) (hq : Q.natDegree<rows.length)
    (hs : ∀ r ∈ rows, QuotientSamplesFor r.2
      (((P.eval (r.1 : ℚ) : ℚ) : ℂ)+Complex.I*((Q.eval (r.1 : ℚ) : ℚ) : ℂ))) :
    complexValue (twoStageCoefficient k rows)=(P.coeff k : ℂ)+Complex.I*(Q.coeff k : ℂ) := by
  apply twoStageCoefficient_correct k rows P Q hn hp hq
  · intro r hr
    exact (recoverAtI_spec r.2 _ (hs r hr)).1
  · intro r hr
    exact (recoverAtI_spec r.2 _ (hs r hr)).2

#print axioms divide_polytime
#print axioms divide_correct
#print axioms divide_valid
#print axioms recoverAtI_polytime
#print axioms recoverAtI_correct
#print axioms recoverAtI_valid
#print axioms twoStageCoefficient_polytime
#print axioms twoStageCoefficient_correct
#print axioms twoStageCoefficient_from_samples
end SourceCountingReduction.GaussianRecoveryRuntime
