import GluonHardness.PhysicalRankStageCertificate

/-! Finite-state readout with one summation level per external leg. Independent
branches share the computed amplitude bank. The arithmetic depth is linear in
the number of legs at fixed alphabet size. -/
noncomputable section
namespace Color.BalancedInclusiveReadout
open FourGluonSeed TransformGateBounds ColoredTransformTable ColoredArrayConvolution
open InclusiveArrayAmplitude PhysicalRankArray RankArrayProgram

def fold {S : Type} [Zero S] [Add S] : List S → S
  | [] => 0
  | a::l => a+fold l

def states {S : Type} [Zero S] [Add S] (q : ℕ) :
    (n : ℕ) → ((Fin n → Fin q) → S) → S
  | 0,f => f Fin.elim0
  | n+1,f => fold (List.ofFn fun i => states q n (fun x => f (Fin.cons i x)))

private theorem fold_eq (l : List ℝ) : fold l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [fold,ih]

theorem states_eq (q n : ℕ) (f : (Fin n → Fin q) → ℝ) : states q n f = ∑ x,f x := by
  induction n with
  | zero => simp [states,Fintype.sum_unique,Subsingleton.elim (α:=Fin 0 → Fin q) default Fin.elim0]
  | succ n ih =>
    rw [states,fold_eq,List.sum_ofFn,←(Fin.consEquiv (fun _ : Fin (n+1) => Fin q)).sum_comp f,
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => ih _

private theorem fold_safe (l : List Wire) (b d : ℕ) (h : ∀ w∈l,Bounded (2^b) d w) :
    Bounded (2^(b+l.length)) (d+l.length) (fold l) := by
  induction l with
  | nil =>
    change |(0:ℝ)|≤_ ∧ |(0:ℝ)|≤_ ∧ 0≤_
    simp
  | cons a l ih =>
    have hs := ih (fun w hw => h w (by simp [hw]))
    have ha := mono (h a (by simp)) (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
      (Nat.le_add_right b l.length)) (Nat.le_add_right d l.length)
    convert add_bound ha hs using 1
    · rw [List.length_cons,←Nat.add_assoc,pow_succ]; ring
    · rfl

theorem states_safe (q n : ℕ) (f : (Fin n → Fin q) → Wire) (b d : ℕ)
    (h : ∀ x,Bounded (2^b) d (f x)) :
    Bounded (2^(b+q*n)) (d+q*n) (states q n f) := by
  induction n with
  | zero => simpa [states] using h Fin.elim0
  | succ n ih =>
    have hh (i : Fin q) := ih (fun x => f (Fin.cons i x)) (fun x => h _)
    have hl := fold_safe (List.ofFn fun i => states q n fun x => f (Fin.cons i x))
      (b+q*n) (d+q*n) (by simp only [List.mem_ofFn]; rintro w ⟨i,rfl⟩; exact hh i)
    simpa only [states,List.length_ofFn,Nat.mul_succ,Nat.add_assoc] using hl

def contraction {S : Type} [Add S] [Mul S] [Sub S] (ε J : Fin 4 → S) : S :=
  ε 0*J 0-ε 1*J 1-ε 2*J 2-ε 3*J 3

def square {S : Type} [Mul S] (z : S) := z*z

def readout {n : ℕ} (p : Fin n → R4) (e : Fin n → Fin 2 → R4) (r : Fin n) :=
  let d := legs p e
  let bank := (sharedBank d).result
  states 16 n fun a => square (contraction (d.wave r (some (a r)))
    (fun μ => read n (get bank (d.color r (some (a r)),μ)) (rootWord r a)))

theorem readout_physical {n : ℕ} (p : Fin n → R4) (e : Fin n → Fin 2 → R4)
    (r : Fin n) (hn : 3≤n) : readout p e r = TreeInclusiveObservable.squaredNorm p e r := by
  rw [←real_inclusive p e hn r]
  unfold readout inclusive
  rw [states_eq]
  apply Finset.sum_congr rfl
  intro a _
  simp only [contract,Complex.normSq_mul,Complex.normSq_neg,map_pow,Complex.normSq_I,
    one_pow,one_mul,Complex.normSq_ofReal,square,contraction,FourGluonSeed.dot]

theorem contraction_safe {b d : ℕ} (ε J : Fin 4 → Wire)
    (he : ∀ i,Bounded (2^b) d (ε i)) (hj : ∀ i,Bounded (2^b) d (J i)) :
    Bounded (2^(2*b+3)) (d+4) (contraction ε J) := by
  have p (i : Fin 4) : Bounded (2^(2*b)) (d+1) (ε i*J i) := by
    simpa [two_mul,pow_add] using mul_bound (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (by norm_num)) (he i) (hj i)
  have step {c e : ℕ} {u v : Wire} (hu : Bounded (2^c) e u) (hv : Bounded (2^c) e v) :
      Bounded (2^(c+1)) (e+1) (u-v) := by simpa [pow_succ,mul_two] using sub_bound hu hv
  have h₁ := step (p 0) (p 1)
  have h₂ := step h₁ (mono (p 2) (pow_le_pow_right₀ (by norm_num) (by omega)) (by omega))
  exact step h₂ (mono (p 3) (pow_le_pow_right₀ (by norm_num) (by omega)) (by omega))

theorem readout_safe {q n b d : ℕ} (ε J : (Fin n → Fin q) → Fin 4 → Wire)
    (he : ∀ a i,Bounded (2^b) d (ε a i)) (hj : ∀ a i,Bounded (2^b) d (J a i)) :
    Bounded (2^(4*b+6+q*n)) (d+5+q*n) (states q n fun a => square (contraction (ε a) (J a))) := by
  apply states_safe
  intro a
  have h := contraction_safe _ _ (he a) (hj a)
  have h' := mul_bound (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)) h h
  rw [←pow_add,show 2*b+3+(2*b+3)=4*b+6 by omega] at h'
  exact h'

end Color.BalancedInclusiveReadout
