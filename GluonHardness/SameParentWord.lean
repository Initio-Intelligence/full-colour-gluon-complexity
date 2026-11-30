import GluonHardness.SelectedWordLimit
import GluonHardness.LocalChannelPass

/-! Exact normalization of chronological same-parent dipoles as local channel passes. -/
noncomputable section
namespace Color.SameParentWord
open DipoleWordBounds DepolarizationMixing DipoleDuality LocalChannelPass SelectedWordLimit
open Filter MetricCurrentEvolution ColorConservation
open scoped BigOperators Topology

theorem dipoleMap_smul {r : ℕ} (i j : Fin r) (c : ℂ) (ρ : StateMatrix r) :
    dipoleMap i j (c • ρ) = c • dipoleMap i j ρ := by
  simp only [dipoleMap, mul_smul_comm, smul_mul_assoc, ← smul_add, Finset.smul_sum]

theorem dipoleMap_same {r : ℕ} (i : Fin r) (ρ : StateMatrix r) :
    dipoleMap i i ρ = (6 : ℂ) • localChannel i ρ := by
  rw [localChannel_eq, smul_smul]
  norm_num
  simp only [dipoleMap, two_smul, Finset.sum_add_distrib]

theorem densityWord_smul {r : ℕ} (w : List (Fin r × Fin r)) (c : ℂ) (ρ : StateMatrix r) :
    densityWord w (c • ρ) = c • densityWord w ρ := by
  induction w generalizing ρ with
  | nil => rfl
  | cons ij w ih => rw [densityWord, dipoleMap_smul, ih]; rfl

/-- The scheduledPass definition acts on the tail first, so this word lists sites in reverse. -/
def passWord {r : ℕ} : {n : ℕ} → (Fin n → Fin r) → List (Fin r × Fin r)
  | 0, _ => []
  | n+1, sites => passWord (fun j : Fin n => sites j.succ) ++ [(sites 0, sites 0)]

theorem passWord_length {r n : ℕ} (sites : Fin n → Fin r) : (passWord sites).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [passWord, ih]

theorem densityWord_pass {r n : ℕ} (sites : Fin n → Fin r) (ρ : StateMatrix r) :
    densityWord (passWord sites) ρ = (6 : ℂ)^n • scheduledPass sites ρ := by
  induction n with
  | zero => simp [passWord, densityWord, scheduledPass]
  | succ n ih =>
    rw [passWord, densityWord_append, ih]
    change dipoleMap (sites 0) (sites 0)
      ((6 : ℂ)^n • scheduledPass (fun j : Fin n => sites j.succ) ρ) = _
    rw [dipoleMap_smul, dipoleMap_same, smul_smul, pow_succ]
    rfl

def mixingWord (r : ℕ) : ℕ → List (Fin r × Fin r)
  | 0 => []
  | k+1 => mixingWord r k ++ passWord (id : Fin r → Fin r)

theorem mixingWord_length (r k : ℕ) : (mixingWord r k).length = r*k := by
  induction k with
  | zero => simp [mixingWord]
  | succ k ih => simp [mixingWord, ih, passWord_length, Nat.mul_succ]

theorem densityWord_mixing (r k : ℕ) (ρ : StateMatrix r) :
    densityWord (mixingWord r k) ρ = (6 : ℂ)^(r*k) • (localPass r)^[k] ρ := by
  induction k with
  | zero => simp [mixingWord, densityWord]
  | succ k ih =>
    rw [mixingWord, densityWord_append, ih, densityWord_smul, densityWord_pass, smul_smul]
    rw [Nat.mul_succ, pow_add, Function.iterate_succ_apply']
    rfl

theorem mixing_then_word_trace {r : ℕ} (k : ℕ) (w : List (Fin r × Fin r))
    (ρ : StateMatrix r) :
    Matrix.trace (densityWord (mixingWord r k ++ w) ρ) =
      (6 : ℂ)^(r*k) * Matrix.trace (wordObservable w * ((localPass r)^[k] ρ)) := by
  rw [densityWord_append, densityWord_mixing, densityWord_smul, Matrix.trace_smul,
    ← word_trace_duality]
  rfl

def wordParent {r : ℕ} (w : List (Fin r × Fin r)) (fallback : Fin r) (n : ℕ) :=
  w[n]?.getD (fallback,fallback)

theorem prefixWord_schedule {r : ℕ} (w : List (Fin r × Fin r)) (fallback : Fin r)
    (n : ℕ) (hn : n ≤ w.length) :
    prefixWord (fun k => (wordParent w fallback k).1)
      (fun k => (wordParent w fallback k).2) n = w.take n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlt : n < w.length := by omega
    rw [prefixWord, ih (by omega), List.take_succ_eq_append_getElem hlt]
    simp [wordParent, hlt]

theorem metric_trace_finite_word_limit {r : ℕ} (hardZ hardW : Fin r → ℂ)
    (w : List (Fin r × Fin r)) (fallback : Fin r) (ρ : StateMatrix r)
    (hρ : ∀ b, totalCharge r b*ρ = 0 ∧ ρ*totalCharge r b = 0)
    (hZ : Function.Injective hardZ) (hW : Function.Injective hardW) :
    Tendsto (fun u => Matrix.trace (((2 : ℂ)^w.length*u^(w.length*(w.length+1))) •
      metricEvolution hardZ hardW
        (originalParents (fun k => (wordParent w fallback k).1))
        (originalParents (fun k => (wordParent w fallback k).2)) ρ w.length u))
      (𝓝[≠] 0) (𝓝 (Matrix.trace (wordObservable w * ρ))) := by
  have ht := metric_trace_word_limit hardZ hardW
    (fun k => (wordParent w fallback k).1) (fun k => (wordParent w fallback k).2)
    ρ hρ hZ hW w.length
  simpa only [prefixWord_schedule w fallback w.length (le_refl _), List.take_length] using ht

theorem mixing_word_observable {r : ℕ} (k : ℕ) (w : List (Fin r × Fin r))
    (ρ : StateMatrix r) :
    Matrix.trace (wordObservable (mixingWord r k ++ w) * ρ) =
      (6 : ℂ)^(r*k) * Matrix.trace (wordObservable w * ((localPass r)^[k] ρ)) := by
  rw [word_trace_duality, mixing_then_word_trace]

#print axioms dipoleMap_same
#print axioms densityWord_pass
#print axioms densityWord_mixing
#print axioms mixing_then_word_trace
#print axioms prefixWord_schedule
#print axioms metric_trace_finite_word_limit
#print axioms mixing_word_observable
end Color.SameParentWord
