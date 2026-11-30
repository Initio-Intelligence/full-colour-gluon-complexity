import GluonHardness.EncodedCurrentDenominatorRuntime
import GluonHardness.EncodedCurrentDenominatorSemantics
import GluonHardness.GaussianRecoveryRuntime

/-! Binary Gaussian rational arithmetic using one integer denominator.
The product of a list uses the bounded integer Gaussian accumulator. -/
namespace BinaryGaussianArithmetic
open Turing.MultiTapeTM EncodedCurrentDenominator
open EncodedSeedCoordinates
open Color.EncodedCurrentDenominatorSemantics
open SourceCountingReduction.RationalInterpolationRuntime SourceCountingReduction.GaussianInterpolationRuntime
abbrev G := (ℤ × ℤ) × ℤ
abbrev enc := encPair (encPair encIntBin encIntBin) encIntBin
def Valid (z : G) := z.2 ≠ 0
noncomputable def val (z : G) : ℂ := realize z.1/(z.2 : ℂ)
def integer (i : ℤ) : G := ((i,0),1)
def join (f : SourceCountingReduction.GaussianInterpolationRuntime.GaussianFraction) : G :=
  ((f.1.1*f.2.2,f.2.1*f.1.2),f.1.2*f.2.2)
def minus (z w : G) : G :=
  ((z.1.1*w.2-w.1.1*z.2,z.1.2*w.2-w.1.2*z.2),z.2*w.2)
def times (z w : G) : G := (mul z.1 w.1,z.2*w.2)
def inverse (z : G) : G := if z.1=(0,0) then integer 0 else
  ((z.1.1*z.2,-z.1.2*z.2),normSq z.1)
def listProd (l : List G) : G := (product (l.map Prod.fst),(l.map Prod.snd).prod)
def listSum (l : List G) : G :=
  join (sumFractions (l.map (fun z => (z.1.1,z.2))),sumFractions (l.map (fun z => (z.1.2,z.2))))

@[fun_prop] theorem integer_time : ComputableInPolyTime integer encIntBin enc := by unfold integer; fun_prop
@[fun_prop] theorem join_time : ComputableInPolyTime join gaussianEncoding enc := by unfold join; fun_prop
@[fun_prop] theorem minus_time : ComputableInPolyTime (fun p : G×G => minus p.1 p.2) (encPair enc enc) enc := by
  unfold minus; fun_prop
@[fun_prop] theorem times_time : ComputableInPolyTime (fun p : G×G => times p.1 p.2) (encPair enc enc) enc := by
  unfold times; fun_prop
@[fun_prop] theorem inverse_time : ComputableInPolyTime inverse enc enc := by unfold inverse; fun_prop
@[fun_prop] theorem product_time : ComputableInPolyTime listProd (encList enc) enc := by unfold listProd; fun_prop
@[fun_prop] theorem sum_time : ComputableInPolyTime listSum (encList enc) enc := by unfold listSum; fun_prop

@[simp] theorem val_integer (i : ℤ) : val (integer i)=(i:ℂ) := by simp [integer,val,realize]
@[simp] theorem valid_integer (i : ℤ) : Valid (integer i) := by simp [Valid,integer]
theorem val_join (z : SourceCountingReduction.GaussianInterpolationRuntime.GaussianFraction)
    (hz : SourceCountingReduction.GaussianRecoveryRuntime.Valid z) :
    val (join z)=complexValue z := by
  have h : (z.1.2:ℂ)≠0 := by exact_mod_cast hz.1
  have h' : (z.2.2:ℂ)≠0 := by exact_mod_cast hz.2
  simp [val,join,realize,complexValue,value]
  field_simp
theorem valid_join (z : SourceCountingReduction.GaussianInterpolationRuntime.GaussianFraction)
    (hz : SourceCountingReduction.GaussianRecoveryRuntime.Valid z) : Valid (join z) := mul_ne_zero hz.1 hz.2

theorem val_minus {z w : G} (hz : Valid z) (hw : Valid w) : val (minus z w)=val z-val w := by
  have h : (z.2:ℂ)≠0 := by exact_mod_cast hz
  have h' : (w.2:ℂ)≠0 := by exact_mod_cast hw
  simp [val,minus,realize]; field_simp; ring

theorem valid_minus {z w : G} (hz : Valid z) (hw : Valid w) : Valid (minus z w) := mul_ne_zero hz hw
theorem valid_times {z w : G} (hz : Valid z) (hw : Valid w) : Valid (times z w) := mul_ne_zero hz hw
theorem val_times (z w : G) : val (times z w)=val z*val w := by simp [val,times,div_mul_div_comm]

private theorem nz_norm {u : Gaussian} (h : u≠(0,0)) : normSq u≠0 := by
  intro he
  apply h
  unfold normSq at he
  exact Prod.ext (by nlinarith [sq_nonneg u.2]) (by nlinarith [sq_nonneg u.1])

theorem valid_inverse (z : G) : Valid (inverse z) := by
  unfold inverse; split
  · exact valid_integer _
  · exact nz_norm ‹_›

theorem val_inverse (z : G) : val (inverse z)=(val z)⁻¹ := by
  unfold inverse
  split
  next h => simp [val,integer,h,realize]
  next h =>
    have hn : (normSq z.1 : ℂ)≠0 := by exact_mod_cast nz_norm h
    rw [realize_normSq] at hn
    have u := left_ne_zero_of_mul hn
    have v := right_ne_zero_of_mul hn
    have he : realize (z.1.1*z.2,-z.1.2*z.2)=(z.2:ℂ)*star (realize z.1) := by simp [realize]; ring
    simp only [val,he,realize_normSq,inv_div]
    field_simp

theorem valid_product (l : List G) (h : ∀ z∈l,Valid z) : Valid (listProd l) := by
  apply List.prod_ne_zero
  rintro hz
  obtain ⟨z,hz,e⟩ := List.mem_map.mp hz
  exact h z hz e

theorem val_product (l : List G) : val (listProd l)=(l.map val).prod := by
  induction l with
  | nil => simp [val,listProd,product,realize]
  | cons i l ih => simpa [val,listProd,product,div_mul_div_comm] using congrArg (val i*·) ih

theorem val_zero {z : G} (hz : Valid z) : val z=0 ↔ z.1=(0,0) := by
  have hn : (z.2:ℂ)≠0 := by exact_mod_cast hz
  simp only [val,div_eq_zero_iff,hn,or_false]
  constructor
  · intro h
    apply Prod.ext
    · have := congrArg Complex.re h; simpa [realize] using this
    · have := congrArg Complex.im h; simpa [realize] using this
  · intro h; simp [h,realize]


private theorem component_valid (l : List G) (h : ∀ z∈l,Valid z) (f : G → ℤ) :
    ∀ r∈l.map (fun z => (f z,z.2)), r.2 ≠ 0 := by
  intro r hr
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
  exact h z hz

theorem valid_sum (l : List G) (h : ∀ z∈l,Valid z) : Valid (listSum l) :=
  valid_join _ ⟨sumFractions_den_ne_zero _ (component_valid l h _),
    sumFractions_den_ne_zero _ (component_valid l h _)⟩

theorem val_sum (l : List G) (h : ∀ z∈l,Valid z) : val (listSum l)=(l.map val).sum := by
  unfold listSum
  rw [val_join _ ⟨sumFractions_den_ne_zero _ (component_valid l h _),
    sumFractions_den_ne_zero _ (component_valid l h _)⟩]
  simp only [complexValue,sumFractions_correct _ (component_valid l h _)]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,Rat.cast_add]
    rw [← ih (by intro z hz; exact h z (.tail _ hz))]
    simp [value,val,realize]
    ring

end BinaryGaussianArithmetic
