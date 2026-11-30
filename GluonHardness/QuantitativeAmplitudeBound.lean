import GluonHardness.NormalizedAmplitudeModel

/-! Complete finite diagram summation and root contraction of normalized expressions. -/
noncomputable section
namespace Color.QuantitativeAmplitudeBound
open FourGluonSeed TreeAmplitudeModel TreeQuantitativeExpression NormalizedTreeBounds
open NormalizedObservableBounds NormalizedAmplitudeModel TreeVertexBounds

theorem normalized_current_eq {n : ℕ} (F : Factors n) (p ε : ℝ → Fin n → R4)
    (c : Fin n → ColorIndex) (N : ℤ) (S : Finset (Fin n)) (t : ℝ) (ht : t ≠ 0)
    (hN : ∀ T ∈ diagrams S, amputatedCost F T ≤ N)
    (hV : ∀ T ∈ diagrams S, AmputatedValidAt F (p t) t T) :
    t^N • amputatedCurrent (p t) (ε t) c S=
      ∑ T ∈ diagrams S, (normalizedExpression F ε c N T).eval t := by
  simp only [amputatedCurrent,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  exact normalized_eq F p ε c N T (hN T hT) t ht (hV T hT)

def limitingReal {n : ℕ} (F : Factors n) (ε : ℝ → Fin n → R4)
    (c : Fin n → ColorIndex) (N : ℤ) (r : Fin n) : ℝ :=
  dot (ε 0 r) ((∑ T ∈ diagrams (Finset.univ.erase r), (normalizedExpression F ε c N T).eval 0) (c r))

theorem real_error {n : ℕ} (F : Factors n) (p ε : ℝ → Fin n → R4)
    (c : Fin n → ColorIndex) (N : ℤ) (r : Fin n) (t K : ℝ) (W : ℕ)
    (ht : t ≠ 0) (hK : 1 ≤ K)
    (hN : ∀ T ∈ diagrams (Finset.univ.erase r), amputatedCost F T ≤ N)
    (hV : ∀ T ∈ diagrams (Finset.univ.erase r), AmputatedValidAt F (p t) t T)
    (hC : ∀ T ∈ diagrams (Finset.univ.erase r), (normalizedExpression F ε c N T).Controlled t K |t|)
    (hW : ∀ T ∈ diagrams (Finset.univ.erase r), (normalizedExpression F ε c N T).weight ≤ W)
    (he : VectorControl (fun x => ε x r) t K |t|) :
    let B := (diagrams (Finset.univ.erase r)).card*(cap K)^W
    |normalizedRealAmplitude (p t) (ε t) c r (t^N)| ≤ 4*K*B ∧
    |limitingReal F ε c N r| ≤ 4*K*B ∧
    |normalizedRealAmplitude (p t) (ε t) c r (t^N)-limitingReal F ε c N r| ≤
      ((W : ℝ)+1)*(4*K*B)*|t| := by
  dsimp only
  have hh := expression_sum_bound (diagrams (Finset.univ.erase r))
    (normalizedExpression F ε c N) t K |t| W hK (abs_nonneg t) hC hW
  have hΔ : CurrentBound
      ((∑ T ∈ diagrams (Finset.univ.erase r), (normalizedExpression F ε c N T).eval t)-
      (∑ T ∈ diagrams (Finset.univ.erase r), (normalizedExpression F ε c N T).eval 0))
      ((W : ℝ)*((diagrams (Finset.univ.erase r)).card*(cap K)^W)*|t|) := by
    convert hh.2.2 using 1
    ring
  have hcap := cap_nonneg (show 0 ≤ K by linarith)
  have hc := contraction_control (fun x => ε x r)
    (fun x => ∑ T ∈ diagrams (Finset.univ.erase r), (normalizedExpression F ε c N T).eval x)
    (c r) t K ((diagrams (Finset.univ.erase r)).card*(cap K)^W) |t| W
    (by linarith) (by positivity) (abs_nonneg t) he hh.1 hh.2.1 hΔ
  simpa only [normalizedRealAmplitude,normalized_current_eq F p ε c N _ t ht hN hV,limitingReal] using hc

theorem full_error {n : ℕ} (F : Factors n) (p : ℝ → Fin n → R4)
    (ε : ℝ → Fin n → Fin 2 → R4) (N : ℤ) (r : Fin n) (t K : ℝ) (W : ℕ)
    (ht : t ≠ 0) (hK : 1 ≤ K)
    (hN : ∀ T ∈ diagrams (Finset.univ.erase r), amputatedCost F T ≤ N)
    (hV : ∀ T ∈ diagrams (Finset.univ.erase r), AmputatedValidAt F (p t) t T)
    (hC : ∀ (h : Fin n → Fin 2) c T, T ∈ diagrams (Finset.univ.erase r) →
      (normalizedExpression F (fun x i => ε x i (h i)) c N T).Controlled t K |t|)
    (hW : ∀ (h : Fin n → Fin 2) c T, T ∈ diagrams (Finset.univ.erase r) →
      (normalizedExpression F (fun x i => ε x i (h i)) c N T).weight ≤ W)
    (he : ∀ a, VectorControl (fun x => ε x r a) t K |t|) :
    let A := 4*K*((diagrams (Finset.univ.erase r)).card*(cap K)^W)
    |(t^N)^2*TreeInclusiveObservable.squaredNorm (p t) (ε t) r-
      (∑ h : Fin n → Fin 2, ∑ c : Fin n → ColorIndex,
        (limitingReal F (fun x i => ε x i (h i)) c N r)^2)| ≤
      (16 : ℝ)^n*(2*A*(((W : ℝ)+1)*A*|t|)) := by
  dsimp only
  have hcap := cap_nonneg (show 0 ≤ K by linarith)
  have hh (h : Fin n → Fin 2) (c : Fin n → ColorIndex) :=
    real_error F p (fun x i => ε x i (h i)) c N r t K W ht hK hN hV
      (hC h c) (hW h c) (he (h r))
  exact normalized_squaredNorm_error (p t) (ε t) r (t^N)
    (fun h c => limitingReal F (fun x i => ε x i (h i)) c N r) _ _
    (by positivity) (by positivity) (fun h c => (hh h c).1)
    (fun h c => (hh h c).2.1) (fun h c => (hh h c).2.2)

#print axioms normalized_current_eq
#print axioms full_error
end Color.QuantitativeAmplitudeBound
