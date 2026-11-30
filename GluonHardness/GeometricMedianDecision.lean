import GluonHardness.GeometricPrecisionBits
import GluonHardness.LogarithmicPhysicalMedian

noncomputable section
namespace GeometricHamiltonian.Labels
open Finset SourceCountingReduction RationalInterpolationRuntime LogarithmicPhysicalMedian
attribute [local instance] Classical.propDecidable
variable {m : ℕ} (G : Labels m)

def oracleValue (i : ℕ) := kernel (G.point (step m) (i+1))
def relative (y : ℚ) (i : ℕ) : Prop :=
  |y-G.oracleValue i|≤((2:ℚ)^bits m)⁻¹*G.oracleValue i

theorem relative_decision (hm : 3≤m) (y : ℕ → ℚ) (hy : ∀ i<m.choose 2+1,G.relative (y i) i) :
    G.hamiltonian ↔ eta m/2<G.reconstruct y := by
  apply G.accuracy_decides hm
  intro i hi
  obtain ⟨ht,htm,htq,_⟩ := parameters m hm
  exact (hy i hi).trans (mul_le_mul_of_nonneg_right (precision_bits m hm)
    (kernel_positive hm (G.legal ht htm htq (by positivity))).le)

abbrev Nodes (m : ℕ) := Fin (m.choose 2+1)
def medianAnswer {Ω : Type} {n : ℕ} (sample : Nodes m → Ω → Fraction) (ω : Fin n → Ω) (i : ℕ) : ℚ :=
  if h : i<m.choose 2+1 then value (ActualFractionMedian.median
    (List.ofFn (fun k => sample ⟨i,h⟩ (ω k)))) else 0

set_option maxHeartbeats 2000000 in
theorem median_decision {Ω : Type} [Fintype Ω] [DecidableEq Ω] (hm : 3≤m)
    (sample : Nodes m → Ω → Fraction) (hv : ∀ i s,(sample i s).2≠0)
    (hg : ∀ i,2*Fintype.card Ω≤3*(univ.filter (fun s => G.relative (value (sample i s)) i)).card) :
    let r := halfRepeats (m.choose 2+1)
    3*(univ.filter (fun ω : Fin (2*r) → Ω =>
      ¬(G.hamiltonian ↔ eta m/2<G.reconstruct (medianAnswer sample ω)))).card ≤
      Fintype.card Ω^(2*r) := by
  classical
  dsimp only
  let μ := fun i : Nodes m => (G.oracleValue i:ℝ)
  let tol := fun i : Nodes m => (((2:ℚ)^bits m)⁻¹*G.oracleValue i:ℝ)
  have agree (i : Nodes m) (v : Fraction) :
      (|(value v:ℝ)-μ i|≤tol i) ↔ G.relative (value v) i := by
    unfold relative; dsimp [μ,tol]; norm_cast
  have h := fraction_batch sample hv μ tol (fun i => by
    change 2*Fintype.card Ω≤3*(univ.filter (fun s => |(value (sample i s):ℝ)-μ i|≤tol i)).card
    simpa only [agree] using hg i)
  have hr : halfRepeats (m.choose 2+1)=halfRepeats (Fintype.card (Nodes m)) := by simp [Nodes]
  rw [hr]
  dsimp only at h
  apply le_trans _ h
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro ω hω
  simp only [mem_filter,mem_univ,true_and] at hω ⊢
  by_contra! hh
  apply hω
  apply G.relative_decision hm
  intro i hi
  simpa [medianAnswer,hi] using (agree ⟨i,hi⟩ _).mp (hh ⟨i,hi⟩)

end GeometricHamiltonian.Labels
