import GluonHardness.RankFixedPointError

namespace Color.RoundedPhysicalEvaluator
open FourGluonSeed TreeVertexBounds RationalPolarizationFrame
open ColoredTransformTable ColoredArrayConvolution RankArrayProgram TransformGateBounds
open PhysicalRankStageCertificate PhysicalRankArray InclusiveArrayAmplitude BalancedInclusiveReadout
open PhysicalCircuitHistory RankGateRelations RankFixedPointError DyadicCircuitEvaluation
variable {q n : ℕ}
section Paired
variable {A B : Type} [Zero A] [Add A] [Mul A] [Sub A] [Zero B] [Add B] [Mul B] [Sub B]
variable {r : A → B → Prop}

theorem loop_rel (h : Compatible r) {a : Data A q n} {b : Data B q n}
    (e : Environment r a b a.singleton b.singleton) (t : ℕ) :
    ∀ o,Tables r (get (iterate a t).result o) (get (iterate b t).result o) := by
  induction t with
  | zero => exact e.current
  | succ t ih =>
    intro o; simp only [iterate,materialize,get_make]
    exact update_rel h {e with current := ih} (t+2) o

theorem bank_rel (h : Compatible r) {a : Data A q n} {b : Data B q n}
    (e : Environment r a b a.singleton b.singleton) (t : ℕ) (o) :
    Tables r (get (amputate a t).result o) (get (amputate b t).result o) := by
  simp only [amputate,materialize,get_make]
  exact numerator_rel h {e with current := loop_rel h e t} o

private theorem fold_rel (h : Compatible r) (l : List A) (m : List B) (hl : List.Forall₂ r l m) :
    r (fold l) (fold m) := by
  induction hl with
  | nil => exact h.zero
  | cons ha _ ih => exact h.add ha ih

private theorem states_rel (h : Compatible r) (q n : ℕ) (f : (Fin n → Fin q) → A)
    (g : (Fin n → Fin q) → B) (hg : ∀ x,r (f x) (g x)) : r (states q n f) (states q n g) := by
  induction n with
  | zero => exact hg _
  | succ n ih =>
    apply fold_rel h
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp,fun i hi hj => ?_⟩
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    exact ih _ _ (fun x => hg _)

end Paired

def scalarRun {A : Type} [Zero A] [Add A] [Sub A] [Mul A] {n : ℕ}
    (a : Data A 16 n) (wave : (Fin n → Fin 16) → Fin 4 → A)
    (r : Fin n) (col : Fin 16 → ColorIndex) : A :=
  let bank := (amputate a (n-3)).result
  states 16 n fun choice => square (contraction (wave choice)
    (fun i => read n (get bank (col (choice r),i)) (rootWord r choice)))

abbrev run {b n : ℕ} (a : Data (Fixed b) 16 n) := scalarRun a

noncomputable section

theorem output_relation {A : Type} [Zero A] [Add A] [Sub A] [Mul A] {r : A → Wire → Prop}
    (h : Compatible r) (p : Fin n → R4) (e : Fin n → Fin 2 → R4)
    (a : Data A 16 n) (wave : (Fin n → Fin 16) → Fin 4 → A) (root : Fin n)
    (ha : let d := annotateData (data (legs p e)); Environment r a d a.singleton d.singleton)
    (hw : ∀ c i,r (wave c i) (literal (e root (state (c root)).1 i))) :
    r (scalarRun a wave root (fun c => (state c).2)) (output p e root) := by
  have bank := bank_rel h ha (n-3)
  apply states_rel h; intro c
  apply h.mul
  all_goals apply h.sub _ (h.mul (hw c 3) (bank _ _))
            apply h.sub _ (h.mul (hw c 2) (bank _ _))
            apply h.sub _ (h.mul (hw c 1) (bank _ _))
            exact h.mul (hw c 0) (bank _ _)

def precision (n L k : ℕ) := bits (outputBits n L) (outputDepth n) k 0

theorem accuracy {n L k : ℕ} (p : Fin n → PhysicalTreeMagnitude.Mom)
    (hp : ∀ i,RationalMomentumHeight.Height L (p i))
    (e : Fin n → Fin 2 → R4) (he : ∀ i j,VectorBound (e i j) 1) (root : Fin n) (hn : 3≤n)
    (a : Data (Fixed (precision n L k)) 16 n)
    (wave : (Fin n → Fin 16) → Fin 4 → Fixed (precision n L k))
    (ha : let d := annotateData (data (legs (fun i => liftQ (p i)) e))
          Environment (Accurate _ (outputDepth n) (2^outputBits n L)) a d a.singleton d.singleton)
    (hw : ∀ c i, |decode (precision n L k) (wave c i).raw - e root (state (c root)).1 i|≤1/2^(precision n L k)) :
    |decode (precision n L k) (run a wave root (fun c => (state c).2)).raw -
      TreeInclusiveObservable.squaredNorm (fun i => liftQ (p i)) e root| ≤ 1/2^k := by
  let M : ℝ := 2^outputBits n L
  let D := outputDepth n
  let b := precision n L k
  let legs' := legs (fun i => liftQ (p i)) e
  have hM : 2≤M := by
    have h : 1≤outputBits n L := by unfold outputBits; omega
    simpa [M] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h
  have goalBound : tolerance b M D≤1/2^k := by
    simpa only [precision,b,M,D,tolerance,Nat.add_zero] using guard_bits (outputBits n L) (outputDepth n) k 0
  have guard : tolerance b M D≤1 := goalBound.trans (by
    exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  have h := RankFixedPointError.compatible hM guard
  have res := output_relation h (fun i => liftQ (p i)) e a wave root ha
    (fun c i => literal_accurate hM (hw c i))
  have exactOut := certified_output p hp e he root hn
  rw [←exactOut.1]
  exact (res.2 exactOut.2.2.1 exactOut.2.2.2).trans ((tolerance_mono b hM exactOut.2.2.2).trans goalBound)

end
end Color.RoundedPhysicalEvaluator
