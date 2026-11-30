import GluonHardness.GaussianRecoveryRuntime

/-! Encoded Gaussian recovery agrees with interpolation of arbitrary supplied
fraction values, including noisy samples. No exact physical polynomial premise. -/
namespace SourceCountingReduction.GaussianRecoveryFunctional
open Polynomial Turing.MultiTapeTM
open RationalInterpolationRuntime IntegerCoefficientRuntime GaussianInterpolationRuntime GaussianRecoveryRuntime
open scoped BigOperators
set_option maxHeartbeats 2000000

def samples {n : ℕ} (nodes : Fin n → ℤ) (values : Fin n → Fraction) : List Sample :=
  List.ofFn (fun i => (nodes i,values i))

noncomputable def rationalFunctional {n : ℕ} (nodes : Fin n → ℤ) (values : Fin n → Fraction) : ℚ[X] :=
  Lagrange.interpolate Finset.univ (fun i => (nodes i : ℚ)) (fun i => value (values i))

theorem samples_own_interpolant {n : ℕ} (hn : 0<n) (nodes : Fin n → ℤ)
    (values : Fin n → Fraction) (hi : Function.Injective nodes) (hv : ∀ i,(values i).2≠0) :
    SamplesFor (samples nodes values) (rationalFunctional nodes values) := by
  have hnodes : Set.InjOn (fun i => (nodes i : ℚ)) (↑(Finset.univ : Finset (Fin n))) := by
    intro i _ j _ h
    apply hi
    change (nodes i : ℚ)=(nodes j : ℚ) at h
    exact_mod_cast h
  constructor
  · apply List.nodup_ofFn.mpr
    intro i j h
    exact hi (congrArg Prod.fst h)
  · intro a ha b hb hab
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
    have he : i=j := hi hab
    subst j
    rfl
  · intro s hs
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact hv i
  · have hd := Lagrange.degree_interpolate_lt (fun i => value (values i)) hnodes
    change (rationalFunctional nodes values).degree<_ at hd
    simp only [Finset.card_univ,Fintype.card_fin] at hd
    simp only [samples,List.length_ofFn]
    by_cases hz : rationalFunctional nodes values=0
    · simpa [hz] using hn
    · exact (Polynomial.natDegree_lt_iff_degree_lt hz).mpr hd
  · intro s hs
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact Lagrange.eval_interpolate_at_node _ hnodes (Finset.mem_univ i)

theorem interpolate_map {n : ℕ} (nodes values : Fin n → ℚ) :
    (Lagrange.interpolate Finset.univ nodes values).map (algebraMap ℚ ℂ)=
      Lagrange.interpolate Finset.univ (fun i => (nodes i : ℂ)) (fun i => (values i : ℂ)) := by
  simp only [Lagrange.interpolate_apply,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simp [Lagrange.basis,Lagrange.basisDivisor,Polynomial.map_prod,Polynomial.map_mul]

def gaussianSamples {n : ℕ} (nodes : Fin n → ℤ) (values : Fin n → GaussianFraction) : GaussianSamples :=
  (samples nodes (fun i => (values i).1),samples nodes (fun i => (values i).2))

noncomputable def functional {n : ℕ} (nodes : Fin n → ℤ) (values : Fin n → GaussianFraction) : ℂ[X] :=
  Lagrange.interpolate Finset.univ (fun i => (nodes i : ℂ)) (fun i => complexValue (values i))

theorem functional_components {n : ℕ} (nodes : Fin n → ℤ) (values : Fin n → GaussianFraction) :
    functional nodes values=
      (rationalFunctional nodes (fun i => (values i).1)).map (algebraMap ℚ ℂ)+
      Polynomial.C Complex.I*(rationalFunctional nodes (fun i => (values i).2)).map (algebraMap ℚ ℂ) := by
  unfold rationalFunctional
  rw [interpolate_map,interpolate_map]
  simp only [Rat.cast_intCast]
  unfold functional complexValue
  simp only [Lagrange.interpolate_apply,Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.C_add,Polynomial.C_mul]
  ring

theorem gaussianAtI_functional {n : ℕ} (hn : 0<n) (nodes : Fin n → ℤ)
    (values : Fin n → GaussianFraction) (hi : Function.Injective nodes) (hv : ∀ i,Valid (values i)) :
    complexValue (gaussianAtI (gaussianSamples nodes values))=(functional nodes values).eval Complex.I := by
  rw [gaussianAtI_correct (gaussianSamples nodes values)
    (rationalFunctional nodes (fun i => (values i).1)) (rationalFunctional nodes (fun i => (values i).2))
    (samples_own_interpolant hn nodes _ hi (fun i => (hv i).1))
    (samples_own_interpolant hn nodes _ hi (fun i => (hv i).2)),functional_components]
  simp [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_map,Polynomial.aeval_def]

theorem gaussianCoefficient_functional {n : ℕ} (hn : 0<n) (k : ℕ) (nodes : Fin n → ℤ)
    (values : Fin n → GaussianFraction) (hi : Function.Injective nodes) (hv : ∀ i,Valid (values i)) :
    complexValue (gaussianCoefficient k (gaussianSamples nodes values))=(functional nodes values).coeff k := by
  rw [gaussianCoefficient_correct k (gaussianSamples nodes values)
    (rationalFunctional nodes (fun i => (values i).1)) (rationalFunctional nodes (fun i => (values i).2))
    (samples_own_interpolant hn nodes _ hi (fun i => (hv i).1))
    (samples_own_interpolant hn nodes _ hi (fun i => (hv i).2)),functional_components]
  simp [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_map]

theorem gaussianAtI_functional_valid {n : ℕ} (nodes : Fin n → ℤ)
    (values : Fin n → GaussianFraction) (hv : ∀ i,Valid (values i)) :
    Valid (gaussianAtI (gaussianSamples nodes values)) := by
  apply gaussianAtI_valid
  · intro s hs
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact (hv i).1
  · intro s hs
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact (hv i).2

theorem recoverAtI_functional {n : ℕ} (hn : 0<n) (nodes : Fin n → ℤ)
    (num den : Fin n → GaussianFraction) (hi : Function.Injective nodes)
    (hnum : ∀ i,Valid (num i)) (hden : ∀ i,Valid (den i))
    (hD : (functional nodes den).eval Complex.I≠0) :
    complexValue (recoverAtI (gaussianSamples nodes num,gaussianSamples nodes den))=
      (functional nodes num).eval Complex.I/(functional nodes den).eval Complex.I := by
  rw [recoverAtI,divide_correct _ _
    (gaussianAtI_functional_valid nodes num hnum) (gaussianAtI_functional_valid nodes den hden)
    (by rwa [gaussianAtI_functional hn nodes den hi hden]),
    gaussianAtI_functional hn nodes num hi hnum,gaussianAtI_functional hn nodes den hi hden]

theorem recoverAtI_functional_valid {n : ℕ} (hn : 0<n) (nodes : Fin n → ℤ)
    (num den : Fin n → GaussianFraction) (hi : Function.Injective nodes)
    (hnum : ∀ i,Valid (num i)) (hden : ∀ i,Valid (den i))
    (hD : (functional nodes den).eval Complex.I≠0) :
    Valid (recoverAtI (gaussianSamples nodes num,gaussianSamples nodes den)) := by
  apply divide_valid _ _ (gaussianAtI_functional_valid nodes num hnum)
    (gaussianAtI_functional_valid nodes den hden)
  rwa [gaussianAtI_functional hn nodes den hi hden]

def rows {m n : ℕ} (outer : Fin m → ℤ) (inner : Fin m → Fin n → ℤ)
    (num den : Fin m → Fin n → GaussianFraction) : List RecoveryRow :=
  List.ofFn (fun i => (outer i,(gaussianSamples (inner i) (num i),gaussianSamples (inner i) (den i))))

theorem twoStageCoefficient_functional {m n : ℕ} (hm : 0<m) (hn : 0<n) (k : ℕ)
    (outer : Fin m → ℤ) (inner : Fin m → Fin n → ℤ) (num den : Fin m → Fin n → GaussianFraction)
    (ho : Function.Injective outer) (hi : ∀ i,Function.Injective (inner i))
    (hnum : ∀ i j,Valid (num i j)) (hden : ∀ i j,Valid (den i j))
    (hD : ∀ i,(functional (inner i) (den i)).eval Complex.I≠0) :
    complexValue (twoStageCoefficient k (rows outer inner num den))=
      (Lagrange.interpolate Finset.univ (fun i => (outer i : ℂ)) (fun i =>
        (functional (inner i) (num i)).eval Complex.I/(functional (inner i) (den i)).eval Complex.I)).coeff k := by
  let values : Fin m → GaussianFraction := fun i =>
    recoverAtI (gaussianSamples (inner i) (num i),gaussianSamples (inner i) (den i))
  have hv : ∀ i,Valid (values i) := fun i =>
    recoverAtI_functional_valid hn (inner i) (num i) (den i) (hi i) (hnum i) (hden i) (hD i)
  have hs : recoveredSamples (rows outer inner num den)=gaussianSamples outer values := by
    simp [recoveredSamples,rows,gaussianSamples,samples,List.map_ofFn,Function.comp_def,values]
  rw [twoStageCoefficient,hs,gaussianCoefficient_functional hm k outer values ho hv]
  apply congrArg (fun P : ℂ[X] => P.coeff k)
  unfold functional
  apply congrArg (fun f : Fin m → ℂ => Lagrange.interpolate Finset.univ (fun i => (outer i : ℂ)) f)
  funext i
  exact recoverAtI_functional hn (inner i) (num i) (den i) (hi i) (hnum i) (hden i) (hD i)

def multiply (z w : GaussianFraction) : GaussianFraction :=
  (subFraction (mulFraction z.1 w.1) (mulFraction z.2 w.2),
   addFraction (mulFraction z.1 w.2) (mulFraction z.2 w.1))

@[fun_prop] theorem multiply_polytime : ComputableInPolyTime
    (fun p : GaussianFraction × GaussianFraction => multiply p.1 p.2)
    (encPair gaussianEncoding gaussianEncoding) gaussianEncoding := by
  unfold multiply
  fun_prop

theorem multiply_valid (z w : GaussianFraction) (hz : Valid z) (hw : Valid w) : Valid (multiply z w) :=
  ⟨mul_ne_zero (mul_ne_zero hz.1 hw.1) (mul_ne_zero hz.2 hw.2),
    mul_ne_zero (mul_ne_zero hz.1 hw.2) (mul_ne_zero hz.2 hw.1)⟩

theorem multiply_correct (z w : GaussianFraction) (hz : Valid z) (hw : Valid w) :
    complexValue (multiply z w)=complexValue z*complexValue w := by
  unfold complexValue multiply
  rw [subFraction_value _ _ (mul_ne_zero hz.1 hw.1) (mul_ne_zero hz.2 hw.2),
    addFraction_value _ _ (mul_ne_zero hz.1 hw.2) (mul_ne_zero hz.2 hw.1)]
  simp only [mulFraction_value]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem weighted_functional {n : ℕ} (nodes : Fin n → ℤ) (weights values : Fin n → GaussianFraction)
    (hw : ∀ i,Valid (weights i)) (hv : ∀ i,Valid (values i)) :
    functional nodes (fun i => multiply (weights i) (values i))=
      Lagrange.interpolate Finset.univ (fun i => (nodes i : ℂ))
        (fun i => complexValue (weights i)*complexValue (values i)) := by
  unfold functional
  apply congrArg (fun f : Fin n → ℂ => Lagrange.interpolate Finset.univ (fun i => (nodes i : ℂ)) f)
  funext i
  exact multiply_correct _ _ (hw i) (hv i)

theorem weightedAtI_functional {n : ℕ} (hn : 0<n) (nodes : Fin n → ℤ)
    (weights values : Fin n → GaussianFraction) (den : GaussianFraction)
    (hi : Function.Injective nodes) (hw : ∀ i,Valid (weights i)) (hv : ∀ i,Valid (values i))
    (hd : Valid den) (hd0 : complexValue den≠0) :
    complexValue (divide (gaussianAtI (gaussianSamples nodes (fun i => multiply (weights i) (values i)))) den)=
      (Lagrange.interpolate Finset.univ (fun i => (nodes i : ℂ))
        (fun i => complexValue (weights i)*complexValue (values i))).eval Complex.I/complexValue den := by
  rw [divide_correct _ _ (gaussianAtI_functional_valid nodes _ (fun i => multiply_valid _ _ (hw i) (hv i))) hd hd0,
    gaussianAtI_functional hn nodes _ hi (fun i => multiply_valid _ _ (hw i) (hv i)),
    weighted_functional nodes weights values hw hv]

theorem weightedCoefficient_functional {n : ℕ} (hn : 0<n) (k : ℕ) (nodes : Fin n → ℤ)
    (weights values : Fin n → GaussianFraction) (hi : Function.Injective nodes)
    (hw : ∀ i,Valid (weights i)) (hv : ∀ i,Valid (values i)) :
    complexValue (gaussianCoefficient k (gaussianSamples nodes (fun i => multiply (weights i) (values i))))=
      (Lagrange.interpolate Finset.univ (fun i => (nodes i : ℂ))
        (fun i => complexValue (weights i)*complexValue (values i))).coeff k := by
  rw [gaussianCoefficient_functional hn k nodes _ hi (fun i => multiply_valid _ _ (hw i) (hv i)),
    weighted_functional nodes weights values hw hv]

/-- One actual supplied node, denominator weight, and arbitrary sample value. -/
abbrev WeightedSample := ℤ × (GaussianFraction × GaussianFraction)
abbrev weightedSampleEncoding :=
  encPair encIntBin (encPair gaussianEncoding gaussianEncoding)

def weightedSamples (data : List WeightedSample) : GaussianSamples :=
  (data.map (fun r => (r.1,(multiply r.2.1 r.2.2).1)),
   data.map (fun r => (r.1,(multiply r.2.1 r.2.2).2)))

def weightedAtI (data : List WeightedSample) (den : GaussianFraction) : GaussianFraction :=
  divide (gaussianAtI (weightedSamples data)) den

def weightedCoefficient (k : ℕ) (data : List WeightedSample) : GaussianFraction :=
  gaussianCoefficient k (weightedSamples data)

attribute [local fun_prop] gaussianAtI_polytime gaussianCoefficient_polytime

@[fun_prop] theorem weightedSamples_polytime : ComputableInPolyTime weightedSamples
    (encList weightedSampleEncoding) gaussianSamplesEncoding := by
  unfold weightedSamples
  fun_prop

@[fun_prop] theorem weightedAtI_polytime : ComputableInPolyTime
    (fun p : List WeightedSample × GaussianFraction => weightedAtI p.1 p.2)
    (encPair (encList weightedSampleEncoding) gaussianEncoding) gaussianEncoding := by
  unfold weightedAtI
  fun_prop

@[fun_prop] theorem weightedCoefficient_polytime : ComputableInPolyTime
    (fun p : ℕ × List WeightedSample => weightedCoefficient p.1 p.2)
    (encPair encUnary (encList weightedSampleEncoding)) gaussianEncoding := by
  unfold weightedCoefficient
  fun_prop

theorem weightedSamples_ofFn {n : ℕ} (nodes : Fin n → ℤ)
    (weights values : Fin n → GaussianFraction) :
    weightedSamples (List.ofFn (fun i => (nodes i,(weights i,values i))))=
      gaussianSamples nodes (fun i => multiply (weights i) (values i)) := by
  simp [weightedSamples,gaussianSamples,samples,List.map_ofFn,Function.comp_def]

theorem weightedAtI_correct {n : ℕ} (hn : 0<n) (nodes : Fin n → ℤ)
    (weights values : Fin n → GaussianFraction) (den : GaussianFraction)
    (hi : Function.Injective nodes) (hw : ∀ i,Valid (weights i)) (hv : ∀ i,Valid (values i))
    (hd : Valid den) (hd0 : complexValue den≠0) :
    complexValue (weightedAtI (List.ofFn (fun i => (nodes i,(weights i,values i)))) den)=
      (Lagrange.interpolate Finset.univ (fun i => (nodes i : ℂ))
        (fun i => complexValue (weights i)*complexValue (values i))).eval Complex.I/complexValue den := by
  rw [weightedAtI,weightedSamples_ofFn]
  exact weightedAtI_functional hn nodes weights values den hi hw hv hd hd0

theorem weightedCoefficient_correct {n : ℕ} (hn : 0<n) (k : ℕ) (nodes : Fin n → ℤ)
    (weights values : Fin n → GaussianFraction) (hi : Function.Injective nodes)
    (hw : ∀ i,Valid (weights i)) (hv : ∀ i,Valid (values i)) :
    complexValue (weightedCoefficient k (List.ofFn (fun i => (nodes i,(weights i,values i)))))=
      (Lagrange.interpolate Finset.univ (fun i => (nodes i : ℂ))
        (fun i => complexValue (weights i)*complexValue (values i))).coeff k := by
  rw [weightedCoefficient,weightedSamples_ofFn]
  exact weightedCoefficient_functional hn k nodes weights values hi hw hv

#print axioms weightedAtI_polytime
#print axioms weightedCoefficient_polytime
#print axioms weightedAtI_correct
#print axioms weightedCoefficient_correct

#print axioms weightedAtI_functional
#print axioms weightedCoefficient_functional
#print axioms multiply_polytime
#print axioms multiply_correct
#print axioms gaussianCoefficient_functional
#print axioms recoverAtI_functional
#print axioms twoStageCoefficient_functional
#print axioms samples_own_interpolant
#print axioms gaussianAtI_functional
end SourceCountingReduction.GaussianRecoveryFunctional
