import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Instances.Rat

/-! Rational sign-isolating intervals for a fixed real algebraic number.
The finite constants are existence data for one fixed machine. -/
noncomputable section
namespace SourceCountingReduction.FixedAlgebraicCouplingIsolation
open Polynomial Set Filter
open scoped Topology

theorem positive_derivative_polynomial (g : ℝ) (hg : IsAlgebraic ℚ g) :
    ∃P : Polynomial ℚ,aeval g P=0 ∧ 0<(aeval g P.derivative : ℝ) := by
  let P := minpoly ℚ g
  have hroot : aeval g P=0 := minpoly.aeval ℚ g
  have hsep : P.Separable := (minpoly.irreducible hg.isIntegral).separable
  have hd : (aeval g P.derivative : ℝ)≠0 := hsep.aeval_derivative_ne_zero hroot
  by_cases hp : 0<(aeval g P.derivative : ℝ)
  · exact ⟨P,hroot,hp⟩
  · refine ⟨-P,by simp [hroot],?_⟩
    simp only [Polynomial.derivative_neg,map_neg]
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hd)

theorem rational_sign_interval (g : ℝ) (hg : IsAlgebraic ℚ g) :
    ∃(P : Polynomial ℚ) (a b : ℚ),(a : ℝ)<g ∧ g<(b : ℝ) ∧
      ∀x∈Icc (a : ℝ) (b : ℝ),(aeval x P≤0 ↔ x≤g) := by
  obtain ⟨P,hroot,hderiv⟩ := positive_derivative_polynomial g hg
  have hcont : Continuous (fun x : ℝ=>aeval x P.derivative) := P.derivative.differentiable_aeval.continuous
  have hevent : ∀ᶠx in 𝓝 g,0<(aeval x P.derivative : ℝ) := hcont.continuousAt.eventually (lt_mem_nhds hderiv)
  obtain ⟨l,u,⟨hgl,hgu⟩,hinterval⟩ := hevent.exists_Ioo_subset
  obtain ⟨a,hla,hag⟩ := exists_rat_btwn hgl
  obtain ⟨b,hgb,hbu⟩ := exists_rat_btwn hgu
  have hmono : StrictMonoOn (fun x : ℝ=>aeval x P) (Icc (a : ℝ) (b : ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) P.differentiable_aeval.continuous.continuousOn
    intro x hx
    rw [P.deriv_aeval]
    have hx' : x∈Icc (a : ℝ) (b : ℝ) := interior_subset hx
    exact hinterval ⟨lt_of_lt_of_le hla hx'.1,lt_of_le_of_lt hx'.2 hbu⟩
  refine ⟨P,a,b,hag,hgb,?_⟩
  intro x hx
  have hgmem : g∈Icc (a : ℝ) (b : ℝ) := ⟨hag.le,hgb.le⟩
  constructor
  · intro h
    by_contra hn
    have hh := hmono hgmem hx (lt_of_not_ge hn)
    dsimp only at hh
    rw [hroot] at hh
    linarith
  · intro h
    have hh := hmono.monotoneOn hx hgmem h
    simpa only [hroot] using hh

#print axioms rational_sign_interval
end SourceCountingReduction.FixedAlgebraicCouplingIsolation
