import GluonHardness.RetainedGrowth

/-!
# A concrete four-gluon tree color density

Conventions: metric (+---), coupling g=1, Feynman gauge; the common diagram
factor -i is explicit. The cubic rule is -f^{abc} V^{μνρ}, the propagator is
-i η^{μν}/q², and the quartic rule is -i times the three standard ff metric
combinations. Primary reference: Fabio Maltoni, QCD Basics, slide 30,
https://cp3.irmp.ucl.ac.be/projects/madgraph/raw-attachment/wiki/SchoolIndia/QCD1.pdf
All external momenta are outgoing. Reversing all momenta from the reference's
incoming convention changes both cubic vertices' signs and leaves each
exchange diagram unchanged. This file formalizes the explicit tree rules;
it does not derive the rules from a quantized Yang–Mills action or prove LSZ.
-/
noncomputable section
namespace Color.FourGluonSeed
open DipoleWordBounds DepolarizationMixing
open scoped Matrix MatrixOrder ComplexOrder
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

abbrev R4 := Fin 4 → ℝ
abbrev Polarizations := Fin 4 → Fin 2

def dot (p q : R4) : ℝ := p 0*q 0-p 1*q 1-p 2*q 2-p 3*q 3

def metric (μ ν : Fin 4) : ℝ := if μ = ν then (if μ = 0 then 1 else -1) else 0

def momentum : Fin 4 → R4 :=
  ![![-1,0,-1,0], ![-1,0,1,0], ![1,1,0,0], ![1,-1,0,0]]

/-- The in-plane transverse direction and the common out-of-plane z direction. -/
def polarization (leg : Fin 4) (a : Fin 2) : R4 :=
  if a = 0 then (if leg = 0 ∨ leg = 1 then ![0,1,0,0] else ![0,0,1,0])
  else ![0,0,0,1]

theorem momentum_null (leg : Fin 4) : dot (momentum leg) (momentum leg) = 0 := by
  fin_cases leg <;> norm_num [dot, momentum]

theorem momentum_conservation : (∑ leg : Fin 4, momentum leg) = 0 := by
  funext μ
  fin_cases μ <;> norm_num [momentum, Fin.sum_univ_succ]

theorem polarization_transverse (leg : Fin 4) (a : Fin 2) :
    dot (momentum leg) (polarization leg a) = 0 := by
  fin_cases leg <;> fin_cases a <;> norm_num [dot, momentum, polarization]

theorem polarization_temporal (leg : Fin 4) (a : Fin 2) : polarization leg a 0 = 0 := by
  fin_cases leg <;> fin_cases a <;> norm_num [polarization]

theorem polarization_orthonormal (leg : Fin 4) (a b : Fin 2) :
    dot (polarization leg a) (polarization leg b) = if a = b then -1 else 0 := by
  fin_cases leg <;> fin_cases a <;> fin_cases b <;> norm_num [dot, polarization]

/-- The two displayed vectors span the real temporal-gauge transverse space. -/
theorem polarization_spans (leg : Fin 4) (v : R4)
    (h0 : v 0 = 0) (hp : dot (momentum leg) v = 0) :
    ∃ a b : ℝ, v = a • polarization leg 0 + b • polarization leg 1 := by
  fin_cases leg
  · refine ⟨v 1,v 3,?_⟩
    have h2 : v 2 = 0 := by simpa [dot, momentum, h0] using hp
    funext μ
    fin_cases μ <;> simp [polarization, h0, h2]
  · refine ⟨v 1,v 3,?_⟩
    have h2 : v 2 = 0 := by simpa [dot, momentum, h0] using hp
    funext μ
    fin_cases μ <;> simp [polarization, h0, h2]
  · refine ⟨v 2,v 3,?_⟩
    have h1 : v 1 = 0 := by simpa [dot, momentum, h0] using hp
    funext μ
    fin_cases μ <;> simp [polarization, h0, h1]
  · refine ⟨v 2,v 3,?_⟩
    have h1 : v 1 = 0 := by simpa [dot, momentum, h0] using hp
    funext μ
    fin_cases μ <;> simp [polarization, h0, h1]

def structureConstant (a b c : ColorIndex) : ℝ := interpret (G a b c) / 2

/-- The uncolored cubic Lorentz vertex with all momenta outgoing. -/
def cubicTensor (p q r : R4) (μ ν κ : Fin 4) : ℝ :=
  (p κ-q κ)*metric μ ν + (q μ-r μ)*metric ν κ + (r ν-p ν)*metric κ μ

/-- Contraction of two external polarizations into the cubic Lorentz vertex. -/
def cubicCurrent (p q r a b : R4) : R4 := fun μ =>
  dot a b * (p μ-q μ) + dot a (q-r) * b μ + dot b (r-p) * a μ

theorem cubicCurrent_contraction (p q r a b : R4) (κ : Fin 4) :
    cubicCurrent p q r a b κ = ∑ μ : Fin 4, ∑ ν : Fin 4,
      (metric μ μ*a μ) * (metric ν ν*b ν) * cubicTensor p q r μ ν κ := by
  fin_cases κ <;> simp [cubicCurrent, cubicTensor, metric, dot, Fin.sum_univ_succ] <;> ring

def pairCurrent (ε : Fin 4 → R4) (i j : Fin 4) : R4 :=
  cubicCurrent (momentum i) (momentum j) (-(momentum i+momentum j)) (ε i) (ε j)

def denominator (i j : Fin 4) : ℝ :=
  dot (momentum i+momentum j) (momentum i+momentum j)

theorem denominators : denominator 0 1 = 4 ∧ denominator 0 2 = -2 ∧ denominator 0 3 = -2 := by
  norm_num [denominator, dot, momentum]

def colorFactor (c : StateConfiguration 4) (i j k l : Fin 4) : ℝ :=
  ∑ a : ColorIndex, structureConstant (c i) (c j) a * structureConstant (c k) (c l) a

/-- A stripped exchange diagram: two cubic vertices and the metric propagator. -/
def exchange (ε : Fin 4 → R4) (c : StateConfiguration 4) (i j k l : Fin 4) : ℝ :=
  colorFactor c i j k l * dot (pairCurrent ε i j) (pairCurrent ε k l) / denominator i j

/-- Literal contraction of the two colored cubic currents, before the common -i. -/
def cubicExchange (ε : Fin 4 → R4) (c : StateConfiguration 4) (i j k l : Fin 4) : ℝ :=
  (∑ a : ColorIndex,
    dot ((-structureConstant (c i) (c j) a) • pairCurrent ε i j)
      ((-structureConstant (c k) (c l) a) • pairCurrent ε k l)) / denominator i j

theorem cubicExchange_eq (ε : Fin 4 → R4) (c : StateConfiguration 4) (i j k l : Fin 4) :
    cubicExchange ε c i j k l = exchange ε c i j k l := by
  have hd (x y : ℝ) (p q : R4) : dot ((-x) • p) ((-y) • q) = x*y*dot p q := by
    simp only [dot, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [cubicExchange, hd]
  rw [← Finset.sum_mul]
  rfl

/-- All three contracted color structures of the Yang–Mills quartic vertex. -/
def contact (ε : Fin 4 → R4) (c : StateConfiguration 4) : ℝ :=
  colorFactor c 0 1 2 3 * (dot (ε 0) (ε 2)*dot (ε 1) (ε 3)-dot (ε 0) (ε 3)*dot (ε 1) (ε 2)) +
  colorFactor c 0 2 1 3 * (dot (ε 0) (ε 1)*dot (ε 2) (ε 3)-dot (ε 0) (ε 3)*dot (ε 1) (ε 2)) +
  colorFactor c 0 3 1 2 * (dot (ε 0) (ε 1)*dot (ε 2) (ε 3)-dot (ε 0) (ε 2)*dot (ε 1) (ε 3))

def strippedAmplitude (ε : Fin 4 → R4) (c : StateConfiguration 4) : ℝ :=
  exchange ε c 0 1 2 3 + exchange ε c 0 2 1 3 + exchange ε c 0 3 1 2 + contact ε c

/-- The three Feynman-gauge exchange diagrams and the quartic diagram, at g=1. -/
def feynmanAmplitude (ε : Fin 4 → R4) (c : StateConfiguration 4) : ℂ :=
  -Complex.I * (cubicExchange ε c 0 1 2 3 : ℂ) +
  -Complex.I * (cubicExchange ε c 0 2 1 3 : ℂ) +
  -Complex.I * (cubicExchange ε c 0 3 1 2 : ℂ) + -Complex.I * (contact ε c : ℂ)

theorem feynmanAmplitude_eq (ε : Fin 4 → R4) (c : StateConfiguration 4) :
    feynmanAmplitude ε c = -Complex.I * (strippedAmplitude ε c : ℂ) := by
  simp only [feynmanAmplitude, cubicExchange_eq, strippedAmplitude, Complex.ofReal_add]
  ring

def allZ : Polarizations := fun _ => 1

def witnessColors : StateConfiguration 4 := ![0,1,0,1]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem witness_diagrams :
    exchange (fun i => polarization i (allZ i)) witnessColors 0 1 2 3 = 0 ∧
    exchange (fun i => polarization i (allZ i)) witnessColors 0 2 1 3 = 0 ∧
    exchange (fun i => polarization i (allZ i)) witnessColors 0 3 1 2 = 3 ∧
    contact (fun i => polarization i (allZ i)) witnessColors = 0 := by
  norm_num [exchange, colorFactor, structureConstant, witnessColors, allZ, polarization,
    pairCurrent, cubicCurrent, denominator, dot, momentum, contact, Fin.sum_univ_succ,
    interpret, G]

theorem witness_amplitude :
    feynmanAmplitude (fun i => polarization i (allZ i)) witnessColors = -3 * Complex.I := by
  rw [feynmanAmplitude_eq]
  simp only [strippedAmplitude, witness_diagrams.1, witness_diagrams.2.1,
    witness_diagrams.2.2.1, witness_diagrams.2.2.2]
  norm_num
  ring

/-- One column per actual physical polarization assignment, one row per color tuple. -/
def amplitudeMatrix : Matrix (StateConfiguration 4) Polarizations ℂ :=
  fun c h => feynmanAmplitude (fun i => polarization i (h i)) c

/-- The color density sums actual tree amplitudes over all 16 physical polarizations. -/
def rawDensity : StateMatrix 4 := amplitudeMatrix * amplitudeMatrix.conjTranspose

theorem rawDensity_entry (c d : StateConfiguration 4) :
    rawDensity c d = ∑ h : Polarizations,
      feynmanAmplitude (fun i => polarization i (h i)) c *
        star (feynmanAmplitude (fun i => polarization i (h i)) d) := rfl

theorem rawDensity_posSemidef : rawDensity.PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose amplitudeMatrix

theorem amplitudeMatrix_ne_zero : amplitudeMatrix ≠ 0 := by
  intro h
  have hh := congrFun (congrFun h witnessColors) allZ
  change feynmanAmplitude (fun i => polarization i (allZ i)) witnessColors = 0 at hh
  rw [witness_amplitude] at hh
  have hi := congrArg Complex.im hh
  norm_num at hi

theorem rawDensity_trace_ne_zero : Matrix.trace rawDensity ≠ 0 := by
  intro h
  exact amplitudeMatrix_ne_zero (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp h)

theorem rawDensity_trace_pos : 0 < Matrix.trace rawDensity :=
  lt_of_le_of_ne rawDensity_posSemidef.trace_nonneg rawDensity_trace_ne_zero.symm

def mass : ℝ := (Matrix.trace rawDensity).re

theorem mass_pos : 0 < mass := (Complex.pos_iff.mp rawDensity_trace_pos).1

theorem rawDensity_trace_eq_mass : Matrix.trace rawDensity = (mass : ℂ) :=
  Complex.eq_re_of_ofReal_le rawDensity_posSemidef.trace_nonneg

/-- The normalized, explicitly constructed physical-polarization color density. -/
def seed : StateMatrix 4 := mass⁻¹ • rawDensity

theorem seed_posSemidef : seed.PosSemidef :=
  rawDensity_posSemidef.smul (inv_nonneg.mpr mass_pos.le)

theorem seed_trace : Matrix.trace seed = 1 := by
  rw [seed, Matrix.trace_smul, rawDensity_trace_eq_mass]
  simp [mass_pos.ne']

theorem seed_density : seed.PosSemidef ∧ Matrix.trace seed = 1 :=
  ⟨seed_posSemidef, seed_trace⟩

/-- The explicit tree seed starts the previously proved retained-color construction. -/
def grownSeed (n : ℕ) : StateMatrix (4+n) := RetainedGrowth.growFour seed n

theorem grownSeed_density (n : ℕ) :
    (grownSeed n).PosSemidef ∧ Matrix.trace (grownSeed n) = 1 :=
  RetainedGrowth.growFour_density seed seed_posSemidef seed_trace n

#print axioms momentum_conservation
#print axioms polarization_orthonormal
#print axioms polarization_spans
#print axioms cubicCurrent_contraction
#print axioms witness_diagrams
#print axioms witness_amplitude
#print axioms rawDensity_posSemidef
#print axioms rawDensity_trace_pos
#print axioms seed_posSemidef
#print axioms seed_trace
#print axioms grownSeed_density
end Color.FourGluonSeed
