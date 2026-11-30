import GluonHardness.TreeSoftLocal

/-! An explicit real rational on-shell recoil family for adding a soft null leg.
This constructs a physical kinematic path rather than assuming its existence. -/
noncomputable section
namespace Color.TreeSoftRecoil
open FourGluonSeed TreeAmplitudeModel

def recoilDenom (p r q : R4) (t : ℝ) : ℝ := dot p r-t*dot q r

def recoilAlpha (p r q : R4) (t : ℝ) : ℝ := t*dot p q/recoilDenom p r q t

def first (p r q : R4) (t : ℝ) : R4 := p-t • q+recoilAlpha p r q t • r

def second (p r q : R4) (t : ℝ) : R4 := (1-recoilAlpha p r q t) • r

/-- A polarization initially transverse also to the recoil reference r. -/
def polarization (p r q B : R4) (t : ℝ) : R4 :=
  B+(t*dot q B/recoilDenom p r q t) • r

theorem conservation (p r q : R4) (t : ℝ) :
    first p r q t+second p r q t+t • q = p+r := by
  funext μ
  simp only [first,second,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem dot_add_left (A B C : R4) : dot (A+B) C = dot A C+dot B C := by
  rw [dot_comm,dot_add_right,dot_comm C A,dot_comm C B]

theorem dot_sub_left (A B C : R4) : dot (A-B) C = dot A C-dot B C := by
  simp only [dot,Pi.sub_apply]
  ring

theorem dot_sub_right (A B C : R4) : dot A (B-C) = dot A B-dot A C := by
  rw [dot_comm,dot_sub_left,dot_comm B A,dot_comm C A]

theorem dot_smul_left (A B : R4) (x : ℝ) : dot (x • A) B = x*dot A B := by
  rw [dot_comm,dot_smul_right,dot_comm B A]

theorem first_null (p r q : R4) (t : ℝ)
    (hp : dot p p = 0) (hr : dot r r = 0) (hq : dot q q = 0)
    (hd : recoilDenom p r q t ≠ 0) : dot (first p r q t) (first p r q t) = 0 := by
  unfold first
  simp only [dot_add_left,dot_add_right,dot_sub_left,dot_sub_right,
    dot_smul_left,dot_smul_right,hp,hr,hq,dot_comm r p,dot_comm r q,dot_comm q p]
  unfold recoilAlpha recoilDenom at *
  field_simp
  ring

theorem second_null (p r q : R4) (t : ℝ) (hr : dot r r = 0) :
    dot (second p r q t) (second p r q t) = 0 := by
  simp only [second,dot_smul_left,dot_smul_right,hr,mul_zero]

theorem reference_pairing (p r q : R4) (t : ℝ) (hr : dot r r = 0) :
    dot (first p r q t) r = recoilDenom p r q t := by
  simp only [first,dot_add_left,dot_sub_left,dot_smul_left,hr,mul_zero,add_zero,recoilDenom]

theorem polarization_transverse (p r q B : R4) (t : ℝ)
    (hB : dot p B = 0) (hrB : dot r B = 0) (hr : dot r r = 0)
    (hd : recoilDenom p r q t ≠ 0) :
    dot (first p r q t) (polarization p r q B t) = 0 := by
  unfold polarization
  rw [dot_add_right,dot_smul_right,reference_pairing p r q t hr]
  simp only [first,dot_add_left,dot_sub_left,dot_smul_left,hB,hrB,mul_zero,add_zero]
  field_simp
  ring

theorem polarization_pairing (p r q B C : R4) (t : ℝ)
    (hrB : dot r B = 0) (hrC : dot r C = 0) (hr : dot r r = 0) :
    dot (polarization p r q B t) (polarization p r q C t) = dot B C := by
  simp only [polarization,dot_add_left,dot_add_right,dot_smul_left,dot_smul_right,
    dot_comm B r,hrB,hrC,hr,mul_zero,add_zero]

theorem values_at_zero (p r q B : R4) :
    first p r q 0 = p ∧ second p r q 0 = r ∧ polarization p r q B 0 = B := by
  simp [first,second,polarization,recoilAlpha]

theorem continuousAt_alpha (p r q : R4) (hpr : dot p r ≠ 0) :
    ContinuousAt (recoilAlpha p r q) 0 := by
  unfold recoilAlpha recoilDenom
  apply ContinuousAt.div
  · fun_prop
  · fun_prop
  · simpa using hpr

theorem continuousAt_first (p r q : R4) (hpr : dot p r ≠ 0) :
    ContinuousAt (first p r q) 0 := by
  have ha := continuousAt_alpha p r q hpr
  unfold first
  fun_prop

theorem continuousAt_second (p r q : R4) (hpr : dot p r ≠ 0) :
    ContinuousAt (second p r q) 0 := by
  have ha := continuousAt_alpha p r q hpr
  unfold second
  fun_prop

theorem continuousAt_polarization (p r q B : R4) (hpr : dot p r ≠ 0) :
    ContinuousAt (polarization p r q B) 0 := by
  have hratio : ContinuousAt (fun t : ℝ => t*dot q B/recoilDenom p r q t) 0 := by
    unfold recoilDenom
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · simpa using hpr
  unfold polarization
  fun_prop

/-- A standard gauge adjustment makes any transverse vector reference-transverse. -/
def referenceGauge (p r B : R4) : R4 := B-(dot r B/dot r p) • p

theorem referenceGauge_transverse (p r B : R4)
    (hp : dot p p = 0) (hB : dot p B = 0) (hpr : dot r p ≠ 0) :
    dot p (referenceGauge p r B) = 0 ∧ dot r (referenceGauge p r B) = 0 := by
  unfold referenceGauge
  rw [dot_sub_right,dot_smul_right,hp,hB]
  constructor
  · ring
  · rw [dot_sub_right,dot_smul_right]
    field_simp
    ring

theorem referenceGauge_pairing (p r B C : R4)
    (hp : dot p p = 0) (hB : dot p B = 0) (hC : dot p C = 0) :
    dot (referenceGauge p r B) (referenceGauge p r C) = dot B C := by
  simp only [referenceGauge,dot_sub_left,dot_sub_right,dot_smul_left,dot_smul_right,
    dot_comm B p,hp,hB,hC,mul_zero,sub_zero]

#print axioms conservation
#print axioms first_null
#print axioms polarization_transverse
#print axioms polarization_pairing
#print axioms continuousAt_first
#print axioms continuousAt_polarization
#print axioms referenceGauge_transverse
#print axioms referenceGauge_pairing
end Color.TreeSoftRecoil
