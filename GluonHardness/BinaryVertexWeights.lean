import Complexity.Computability.Machines.Turing.MultiTape.Encodings.Finite
import GluonHardness.ExactColorWeightField
import GluonHardness.BinaryScatteringRuntime
import GluonHardness.BinaryQuadraticRounding

namespace Color.BinaryVertexWeights
open Turing.MultiTapeTM SourceCountingReduction RationalInterpolationRuntime GaussianRecoveryRuntime
open BinaryScatteringPreparation ExactColorWeightField SeparableTreeVertices FourGluonSeed
open BinaryQuadraticRounding (Pair pairEnc)
set_option maxHeartbeats 1600000

def liftPair (z : ExactColorWeightField.Q3) : Pair := (rat z.re,rat z.im)
def scale (r : Fraction) (z : Pair) : Pair := (mulFraction r z.1,mulFraction r z.2)
def add (a b : Pair) : Pair := (addFraction a.1 b.1,addFraction a.2 b.2)
def Represents (z : Pair) (x : ℝ) : Prop :=
  z.1.2≠0 ∧ z.2.2≠0 ∧ (value z.1:ℝ)+(value z.2:ℝ)*Real.sqrt 3=x

theorem lift_rep (z : ExactColorWeightField.Q3) : Represents (liftPair z) (realMap z) := by
  exact ⟨(rep_rat _).1,(rep_rat _).1,by rw [real_pair]; simp only [liftPair,(rep_rat _).2]⟩

theorem scale_rep {r z a x} (hr : Rep r a) (hz : Represents z x) :
    Represents (scale r z) ((a:ℝ)*x) := by
  obtain ⟨h,j,rfl⟩ := hz
  refine ⟨mul_ne_zero hr.1 h,mul_ne_zero hr.1 j,?_⟩
  simp only [scale,mulFraction_value,Rat.cast_mul,hr.2]; ring

theorem add_rep {z w x y} (hz : Represents z x) (hw : Represents w y) :
    Represents (add z w) (x+y) := by
  obtain ⟨a,b,rfl⟩ := hz; obtain ⟨c,d,rfl⟩ := hw
  refine ⟨mul_ne_zero a c,mul_ne_zero b d,?_⟩
  simp only [add,addFraction_value _ _ a c,addFraction_value _ _ b d,Rat.cast_add]; ring

def cubic (p : Momenta) (s : Mask) (o i j : Component) : Pair :=
  let term := fun k : Fin 4 => scale (coord p s k) (liftPair (leftBasis o i j k))
  add (add (add (term 0) (term 1)) (term 2)) (term 3)

def quarticPair (o i j k : Component) := liftPair (contactBasis o i j k)

theorem cubic_rep {n : ℕ} (p : Fin n → RationalMomentumHeight.Q4) (s : Finset (Fin n))
    (o i j : Component) : Represents (cubic (encoded p) (mask s) o i j)
    (leftWeight o i j (TreePartitions.subsetMomentum (fun i => RationalPolarizationFrame.liftQ (p i)) s)) := by
  have h (k : Fin 4) := scale_rep (coord_correct p s k) (lift_rep (leftBasis o i j k))
  have hs := add_rep (add_rep (add_rep (h 0) (h 1)) (h 2)) (h 3)
  rw [←PreparedRankCoefficients.left_form,PreparedRankCoefficients.form,Fin.sum_univ_four]
  simpa only [cubic,left_real,TreePartitions.subsetMomentum,Finset.sum_apply,Rat.cast_sum,RationalPolarizationFrame.liftQ] using hs

theorem quartic_rep (o i j k : Component) : Represents (quarticPair o i j k) (contact o i j k) := by
  simpa [quarticPair,←contact_real] using lift_rep (contactBasis o i j k)

abbrev Triple := (Component×Component)×Component
abbrev Quad := Triple×Component
noncomputable abbrev triEnc := encFinite Triple
noncomputable abbrev quadEnc := encFinite Quad

@[fun_prop] theorem scale_time {α : Type} {E : α ↪ List Bool} {r : α → Fraction} {z : α → Pair}
    (hr : ComputableInPolyTime r E fractionEncoding) (hz : ComputableInPolyTime z E pairEnc) :
    ComputableInPolyTime (fun x => scale (r x) (z x)) E pairEnc := by
  exact (mul_time hr hz.fst').prod (mul_time hr hz.snd')

@[fun_prop] theorem add_time {α : Type} {E : α ↪ List Bool} {z w : α → Pair}
    (hz : ComputableInPolyTime z E pairEnc) (hw : ComputableInPolyTime w E pairEnc) :
    ComputableInPolyTime (fun x => add (z x) (w x)) E pairEnc := by
  have h := addFraction_polytime.comp (hz.fst'.prod hw.fst')
  have j := addFraction_polytime.comp (hz.snd'.prod hw.snd')
  exact h.prod j

theorem cubic_polytime : ComputableInPolyTime (fun x : (Momenta×Mask)×Triple =>
    cubic x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2) (encPair inputEnc triEnc) pairEnc := by
  let E := encPair inputEnc triEnc
  have term (k : Fin 4) : ComputableInPolyTime (fun x : (Momenta×Mask)×Triple =>
      scale (coord x.1.1 x.1.2 k) (liftPair (leftBasis x.2.1.1 x.2.1.2 x.2.2 k))) E pairEnc := by
    apply scale_time
    · apply coord_time <;> fun_prop
    · have tab : ComputableInPolyTime (fun y : Triple => liftPair (leftBasis y.1.1 y.1.2 y.2 k)) triEnc pairEnc := .of_finite _
      exact tab.comp (show ComputableInPolyTime (fun x : (Momenta×Mask)×Triple => x.2) E triEnc by fun_prop)
  exact add_time (add_time (add_time (term 0) (term 1)) (term 2)) (term 3)

theorem quartic_polytime : ComputableInPolyTime (fun x : Quad => quarticPair x.1.1.1 x.1.1.2 x.1.2 x.2) quadEnc pairEnc :=
  .of_finite _

end Color.BinaryVertexWeights
