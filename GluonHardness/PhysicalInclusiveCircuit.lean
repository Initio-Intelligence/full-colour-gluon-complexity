import GluonHardness.PhysicalCircuitHistory

noncomputable section
namespace Color.PhysicalCircuitHistory
open FourGluonSeed TreeVertexBounds RationalPolarizationFrame
open ColoredTransformTable ColoredArrayConvolution RankArrayProgram TransformGateBounds
open PhysicalRankStageCertificate PhysicalRankArray InclusiveArrayAmplitude BalancedInclusiveReadout

def output {n : ℕ} (p : Fin n → R4) (e : Fin n → Fin 2 → R4) (r : Fin n) : Wire :=
  let d := legs p e
  let b := (amputate (annotateData (data d)) (n-3)).result
  states 16 n fun a => square (contraction (fun i => literal (d.wave r (some (a r)) i))
    (fun i => read n (get b (d.color r (some (a r)),i)) (rootWord r a)))

private theorem fold_value (l : List Wire) : (fold l).value=fold (l.map Wire.value) := by
  induction l with
  | nil => rfl
  | cons a l ih => change a.value+(fold l).value=_; rw [ih]; rfl

theorem states_value (q n : ℕ) (f : (Fin n → Fin q) → Wire) :
    (states q n f).value=states q n (fun a => (f a).value) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [states,fold_value,List.map_ofFn]
    congr 2; funext i; exact ih _

def outputBits (n L : ℕ) := 4*stageBits n L+6+16*n
def outputDepth (n : ℕ) := (n-3+1)*layers n+5+16*n

theorem certified_output {n L} (p : Fin n → PhysicalTreeMagnitude.Mom) (hp : ∀ i,RationalMomentumHeight.Height L (p i))
    (e : Fin n → Fin 2 → R4) (he : ∀ i j,VectorBound (e i j) 1)
    (r : Fin n) (hn : 3≤n) :
    Certified (2^outputBits n L) (outputDepth n) (output (fun i => liftQ (p i)) e r)
      (TreeInclusiveObservable.squaredNorm (fun i => liftQ (p i)) e r) := by
  let d := legs (fun i => liftQ (p i)) e
  let b := (amputate (annotateData (data d)) (n-3)).result
  have hb := root p hp d rfl (fun i j => he i _) (n-3)
  let eps := fun (a : Fin n → Fin 16) (i : Fin 4) => literal (d.wave r (some (a r)) i)
  let cur := fun (a : Fin n → Fin 16) (i : Fin 4) => read n (get b (d.color r (some (a r)),i)) (rootWord r a)
  let curR := fun (a : Fin n → Fin 16) (i : Fin 4) =>
    read n (get (sharedBank d).result (d.color r (some (a r)),i)) (rootWord r a)
  have hc (a i) : (cur a i).value=curR a i := (hb _ _).1
  constructor
  · rw [←readout_physical _ _ _ hn]
    change (states 16 n (fun a => square (contraction (eps a) (cur a)))).value=_
    rw [states_value]
    apply congrArg (states 16 n); funext a
    let expr := fun (v : Fin 4 → ℝ) => square (contraction (d.wave r (some (a r))) v)
    change expr (fun i => (cur a i).value)=expr (curR a)
    exact congrArg expr (funext (hc a))
  · apply readout_safe (ε:=eps) (J:=cur)
    · intro a i
      have h : |(d.wave r (some (a r))) i|≤1 := he r _ i
      have hM := h.trans (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=stageBits n L))
      exact ⟨hM,hM,Nat.zero_le _⟩
    · intro a i; exact (hb _ _).2

end Color.PhysicalCircuitHistory
