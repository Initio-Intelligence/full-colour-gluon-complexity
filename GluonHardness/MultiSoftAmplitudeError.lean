import GluonHardness.MultiSoftQuantitativeTree
import GluonHardness.QuantitativeAmplitudeBound
import GluonHardness.MultiSoftPolarizationControl

/-! Absolute finite-energy error for the literal full inclusive amplitude.
The reference value is explicit; its identification with the ordered-current
limit is a separate uniqueness step. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
namespace Color.MultiSoftAmplitudeError
open FourGluonSeed TreeAmplitudeModel TreePartitions MultiSoftRecoil MultiSoftPolynomial
open MultiSoftQuantitativeTree MultiSoftPolarizationControl TreeQuantitativeExpression
open NormalizedTreeBounds QuantitativeAmplitudeBound

def normalizationPower (m : ℕ) : ℤ := ((m : ℤ)*(m+1))/2
def uniformWeight (m : ℕ) : ℕ := 3*(3+m)+1
def control (m : ℕ) (A B : ℝ) : ℝ := totalControl m A (polarizationScale m A B)
def amplitudeBound (m : ℕ) (A B : ℝ) : ℝ :=
  4*control m A B*((diagrams (Finset.univ.erase (0 : Fin (4+m)))).card*
    (cap (control m A B))^(uniformWeight m))

def referenceValue {m : ℕ} (q : Fin m → R4) (hq : MultiSoftChannelUnits.DirectionSeparation q)
    (E : Fin m → Fin 2 → R4) : ℝ :=
  ∑ h : Fin (4+m) → Fin 2, ∑ c : Fin (4+m) → ColorIndex,
    (limitingReal (factors q hq) (fun x i => fullPolarizations q E (diagonalEnergy x) i (h i))
      c (normalizationPower m) 0)^2

theorem full_error {m : ℕ} (q : Fin m → R4) (hq : MultiSoftChannelUnits.DirectionSeparation q)
    (E : Fin m → Fin 2 → R4) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ i μ, |q i μ| ≤ A) (hE : ∀ i a μ, |E i a μ| ≤ B)
    (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ))
    (t : ℝ) (ht0 : t ≠ 0) (ht : |t| ≤ 1)
    (hR : MultiSoftFactorControl.recoilScale m A*|t| ≤ 2)
    (hU : MultiSoftUnitBounds.variationScale m A*|t| ≤ 1/512) :
    |(t^(normalizationPower m))^2*TreeInclusiveObservable.squaredNorm
      (fullMomenta q (diagonalEnergy t)) (fullPolarizations q E (diagonalEnergy t)) 0-
      referenceValue q hq E| ≤
      (16 : ℝ)^(4+m)*(2*amplitudeBound m A B*
        (((uniformWeight m : ℕ) : ℝ)+1)*amplitudeBound m A B*|t|) := by
  have hK := (totalControl_bounds m A (polarizationScale m A B)).1
  have hpol (i : Fin (4+m)) (a : Fin 2) := full_polarization_control q E A B hA hB hbound hE t ht hR i a
  have hN (T : TreeAmplitudeModel.Tree (4+m)) (hT : T ∈ diagrams (Finset.univ.erase (0 : Fin (4+m)))) :=
    root_cost_bound q hq (⟨T,hT⟩ : Diagram _)
  have hV (T : TreeAmplitudeModel.Tree (4+m)) (hT : T ∈ diagrams (Finset.univ.erase (0 : Fin (4+m)))) :=
    root_amputated_valid_small q hq A hA hbound hqi t ht0 ht hR hU (⟨T,hT⟩ : Diagram _)
  have hC (h : Fin (4+m) → Fin 2) (c : Fin (4+m) → ColorIndex)
      (T : TreeAmplitudeModel.Tree (4+m)) (hT : T ∈ diagrams (Finset.univ.erase (0 : Fin (4+m)))) :=
    normalized_controlled_total q hq A (polarizationScale m A B) hA hbound hqi
      (fun x i => fullPolarizations q E (diagonalEnergy x) i (h i)) c t ht hR hU
      (fun i => hpol i (h i)) (⟨T,hT⟩ : Diagram _)
  have hW (h : Fin (4+m) → Fin 2) (c : Fin (4+m) → ColorIndex)
      (T : TreeAmplitudeModel.Tree (4+m)) (hT : T ∈ diagrams (Finset.univ.erase (0 : Fin (4+m)))) :
      (normalizedExpression (factors q hq) (fun x i => fullPolarizations q E (diagonalEnergy x) i (h i))
        c (normalizationPower m) T).weight ≤ uniformWeight m := by
    have hh := (mem_diagrams _ _).mp hT
    have hl : T.leaves.length=3+m := by
      rw [← List.toFinset_card_of_nodup hh.2.1,hh.2.2]
      simp
    simpa only [hl,uniformWeight] using normalized_weight (factors q hq)
      (fun x i => fullPolarizations q E (diagonalEnergy x) i (h i)) c (normalizationPower m) T
  have hh := QuantitativeAmplitudeBound.full_error (factors q hq) (diagonalMomenta q)
    (fun x => fullPolarizations q E (diagonalEnergy x)) (normalizationPower m) 0 t
    (control m A B) (uniformWeight m) ht0 hK hN hV hC hW
    (fun a => MultiSoftMomentumControl.vector_mono (hpol 0 a)
      (totalControl_bounds m A (polarizationScale m A B)).2.1 (abs_nonneg t))
  simpa only [diagonalMomenta,MultiSoftJointMomentum.actualMomenta,← diagonalEnergy_ratio,referenceValue,amplitudeBound,control,mul_assoc] using hh

#print axioms full_error
end Color.MultiSoftAmplitudeError
