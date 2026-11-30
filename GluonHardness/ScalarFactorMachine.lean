import GluonHardness.BinaryPreparationCost
import GluonHardness.PhysicalScalarFactors
import Cslib.Foundations.Data.Polynomial.Monotone

namespace Color.ScalarFactorMachine
open Turing.MultiTapeTM SourceCountingReduction RationalInterpolationRuntime
open BinaryScatteringPreparation ScalarProductField
open SeparableTreeVertices (Component)
open BinaryVertexWeights (Quad quadEnc triEnc cubic quarticPair)

abbrev Args := Momenta × Mask × Mask × (ℕ×ℕ×ℕ) × Quad × ℕ
noncomputable abbrev argsEnc := encPair momsEnc (encPair maskEnc (encPair maskEnc (encPair
  (encPair encUnary (encPair encUnary encUnary)) (encPair quadEnc encUnary))))

def vertex (x : Args) := x.2.2.2.2.1
def index (x : Args) := x.2.2.2.1
def tag (x : Args) := x.2.2.2.2.2

def left (x : Args) := cubic x.1 x.2.1 (vertex x).1.1.1 (vertex x).1.1.2 (vertex x).1.2
def right (x : Args) := cubic x.1 x.2.2.1 (vertex x).1.1.1 (vertex x).1.2 (vertex x).1.1.2
def wave (x : Args) := frameEntry x.1 (index x).1 (index x).2.1 (index x).2.2

def evaluate (x : Args) : Triple :=
  if tag x=0 then ((0,0),1) else if tag x=1 then ((1,0),1)
  else if tag x=2 then ScalarProductField.embed (wave x) else if tag x=3 then ScalarProductField.embed (negative (wave x))
  else if tag x=4 then ScalarProductField.embed (reciprocal x.1 x.2.1)
  else if tag x=5 then fromPair (BinaryVertexWeights.add (left x) (right x))
  else fromPair (quarticPair (vertex x).1.1.1 (vertex x).1.1.2 (vertex x).1.2 (vertex x).2)

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
@[fun_prop] theorem vertex_time : ComputableInPolyTime vertex argsEnc quadEnc := by unfold vertex; fun_prop
@[fun_prop] theorem tag_time : ComputableInPolyTime tag argsEnc encUnary := by unfold tag; fun_prop
attribute [local irreducible] wave left right frameEntry BinaryVertexWeights.cubic BinaryVertexWeights.quarticPair

theorem wave_time : ComputableInPolyTime wave argsEnc fractionEncoding := by
  have arg : ComputableInPolyTime (fun x : Args => (((x.1,(index x).1),(index x).2.1),(index x).2.2)) argsEnc
      (encPair (encPair (encPair momsEnc encUnary) encUnary) encUnary) := by unfold index; fun_prop
  apply (frameEntry_polytime.comp arg).of_enc_eq
  intro x; unfold wave; rfl
@[fun_prop] theorem embed_time : ComputableInPolyTime ScalarProductField.embed fractionEncoding encoding := by unfold ScalarProductField.embed; fun_prop

attribute [local irreducible] reciprocal ScalarProductField.fromPair ScalarProductField.embed

theorem left_time : ComputableInPolyTime left argsEnc BinaryQuadraticRounding.pairEnc := by
  have hv : ComputableInPolyTime (fun v : Quad => v.1) quadEnc triEnc := .of_finite _
  have hx := hv.comp vertex_time
  have hm : ComputableInPolyTime (fun x : Args => (x.1,x.2.1)) argsEnc inputEnc := by fun_prop
  apply (BinaryVertexWeights.cubic_polytime.comp (hm.prod hx)).of_enc_eq
  intro x; unfold left; rfl

theorem right_time : ComputableInPolyTime right argsEnc BinaryQuadraticRounding.pairEnc := by
  have hv : ComputableInPolyTime (fun v : Quad => ((v.1.1.1,v.1.2),v.1.1.2)) quadEnc triEnc := .of_finite _
  have hx := hv.comp vertex_time
  have hm : ComputableInPolyTime (fun x : Args => (x.1,x.2.2.1)) argsEnc inputEnc := by fun_prop
  apply (BinaryVertexWeights.cubic_polytime.comp (hm.prod hx)).of_enc_eq
  intro x; unfold right; rfl

theorem evaluate_time : ComputableInPolyTime evaluate argsEnc encoding := by
  have hr := reciprocal_polytime.comp (show ComputableInPolyTime (fun x : Args => (x.1,x.2.1)) argsEnc inputEnc by fun_prop)
  have hq := BinaryVertexWeights.quartic_polytime.comp vertex_time
  have hc := BinaryVertexWeights.add_time left_time right_time
  have hw := embed_time.comp wave_time
  have hn := embed_time.comp (negative_time wave_time)
  have hp := embed_time.comp hr
  have h₅ := from_time.comp hc
  have h₆ := from_time.comp hq
  unfold evaluate; fun_prop

def Small (n : ℕ) (x : Args) := x.2.1.length≤n ∧ x.2.2.1.length≤n ∧ (index x).1≤n ∧
  (index x).2.1≤1 ∧ (index x).2.2≤3 ∧ tag x≤6

theorem args_length (n : ℕ) (x : Args) (hs : Small n x) :
    (argsEnc x).length≤16*((momsEnc x.1).length+n+Nat.card Quad+16) := by
  obtain ⟨a,b,c,d,e,f⟩ := hs
  have m₁ := BinaryPreparationCost.mask_size x.2.1
  have m₂ := BinaryPreparationCost.mask_size x.2.2.1
  have hq := length_encFinite_lt (vertex x)
  simp only [argsEnc,length_encPair,encUnary_apply,List.length_replicate]
  change (quadEnc (vertex x)).length<Nat.card Quad at hq
  unfold index tag vertex at *; omega

theorem output_height (x : Triple) : Height (encoding x).length x := by
  have hi (z : ℤ) : z.natAbs≤2^(encIntBin z).length := by
    rw [length_encIntBin,pow_succ]; have := Nat.lt_size_self z.natAbs; omega
  have hx := length_encPair (enc₁:=encPair encIntBin encIntBin) (enc₂:=encIntBin) x
  have hy := length_encPair (enc₁:=encIntBin) (enc₂:=encIntBin) x.1
  unfold Height
  refine ⟨(hi _).trans (Nat.pow_le_pow_right (by decide) ?_), (hi _).trans (Nat.pow_le_pow_right (by decide) ?_),
    (hi _).trans (Nat.pow_le_pow_right (by decide) ?_)⟩ <;> change _≤(encPair _ _ x).length <;> omega

noncomputable def overhead := Nat.card Quad+16
attribute [local irreducible] evaluate

private theorem polynomial_length : ∃ p : Polynomial ℕ,∀ x : Args,
    (encoding (evaluate x)).length≤p.eval (argsEnc x).length := by
  exact ((ComputableInPolyTime.encoding_length encoding).comp evaluate_time).polyBounded.exists_polynomial

theorem bounded : ∃ P : Polynomial ℕ,∀ n x,Small n x →
    Height (P.eval ((momsEnc x.1).length+n)) (evaluate x) := by
  obtain ⟨p,hp⟩ := polynomial_length
  let q : Polynomial ℕ := 16*(Polynomial.X+Polynomial.C overhead)
  refine ⟨p.comp q,?_⟩
  intro n x hx
  have hsz : (argsEnc x).length≤16*(((momsEnc x.1).length+n)+overhead) := by
    simpa only [overhead,Nat.add_assoc] using args_length n x hx
  have h := (hp x).trans (p.eval_mono hsz)
  have hq : q.eval ((momsEnc x.1).length+n)=16*(((momsEnc x.1).length+n)+overhead) := by simp only [q,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_ofNat]
  rw [Polynomial.eval_comp,hq]
  obtain ⟨a,b,c⟩ := output_height (evaluate x)
  exact ⟨a.trans (Nat.pow_le_pow_right (by decide) h),b.trans (Nat.pow_le_pow_right (by decide) h),
    c.trans (Nat.pow_le_pow_right (by decide) h)⟩

end Color.ScalarFactorMachine
