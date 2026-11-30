import GluonHardness.StreamingScalarEvaluator

namespace Color.StreamingAccumulator
open StreamingScalarEvaluator ScalarTermCounter InclusiveScalarMonomials BinaryScatteringPreparation
open FourGluonSeed PhysicalScalarFactors RationalPolarizationFrame ScalarProductField

abbrev Box {n} (r : Fin n) := (Fin n → Fin 2) × (Fin n → ColorIndex) × Fin (limit r) × Fin (limit r)
def steps {n} (r : Fin n) := 2^n*(8^n*(limit r*limit r))
def layout {n} (r : Fin n) : Box r ≃ Fin (steps r) :=
  combine finFunctionFinEquiv (combine finFunctionFinEquiv (combine (Equiv.refl _) (Equiv.refl _)))

def item {n} (p : Momenta) (r : Fin n) (b : ℕ) (j : Box r) :=
  (decode r j.2.2.1.val).elim 0 (fun x => (decode r j.2.2.2.val).elim 0
    (fun y => integer p r b (j.1,j.2.1,x,y)))

def evaluate {n} (p : Momenta) (r : Fin n) (b : ℕ) :=
  finiteScan (fun i => item p r b ((layout r).symm i))

private theorem term_sum {n} (r : Fin n) (f : Term r → ℤ) :
    (∑ i : Fin (limit r),(decode r i.val).elim 0 f)=∑ s,f s := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (decode r i).elim 0 f),scan_sum]

theorem agrees {n} (p : Momenta) (r : Fin n) (b : ℕ) : evaluate p r b=run p r b := by
  rw [evaluate,finiteScan_eq,Equiv.sum_comp,run_eq]
  simp only [Fintype.sum_prod_type,item]
  apply Finset.sum_congr rfl; intro h _
  apply Finset.sum_congr rfl; intro c _
  calc
    _ = ∑ i : Fin (limit r),(decode r i.val).elim 0 (fun x => ∑ y,integer p r b (h,c,x,y)) := by
      apply Finset.sum_congr rfl; intro i _
      cases hi : decode r i.val with
      | none => simp
      | some x => simp only [Option.elim_some]; exact term_sum r _
    _ = _ := term_sum r _

theorem steps_le {n} (r : Fin n) : steps r≤2^(guard n) := by
  have hn : (Finset.univ.erase r).card≤n := by simpa using (Finset.univ.erase r).card_le_univ
  have h₁ := Nat.pow_le_pow_right (n:=n+3) (by omega) (Nat.mul_le_mul_left 2 hn)
  have h₂ := Nat.pow_le_pow_left (Nat.lt_size_self (n+3)).le (2*n)
  let M := (2^(n+3).size)^(2*n)*4*32^(2*n)
  have hm : limit r≤M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 4 (h₁.trans h₂))
  calc
    _ ≤ 2^n*(8^n*(M*M)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hm hm))
    _ = _ := by
      simp only [M,StreamingScalarEvaluator.guard,show (8:ℕ)=2^3 by decide,show (4:ℕ)=2^2 by decide,show (32:ℕ)=2^5 by decide,
        ←pow_mul,←pow_add]
      congr 1; ring

theorem item_bound {n L} (p : Fin n → RationalMomentumHeight.Q4) (hp : ∀ i,RationalMomentumHeight.Height L (p i))
    (hn : ∀ i,RationalMomentumHeight.dot (p i) (p i)=0) (hne : ∀ i,p i≠0) (r : Fin n) (b : ℕ) (j : Box r) :
    (item (encoded p) r b j).natAbs≤2^(b+2*(PhysicalTreeMagnitude.vertexBits n L*n))+1 := by
  unfold item
  cases hs : decode r j.2.2.1.val with
  | none => simp
  | some x =>
    cases ht : decode r j.2.2.2.val with
    | none => simp
    | some y =>
      let J : Index r := (j.1,j.2.1,x,y)
      have herr := rounded p r J b
      have hmag := ScalarMonomialMagnitude.contribution_bound p hp (fun i a => liftQ (frame (p i) a))
        (fun i a μ => by exact_mod_cast frame_bounded (hn i) (hne i) a μ) r J
      let z := integer (encoded p) r b J
      let v := contribution (fun i => liftQ (p i)) (fun i a => liftQ (frame (p i) a)) r J
      change |(z:ℝ)/2^b-v|≤_ at herr
      change |v|≤_ at hmag
      have hh := (abs_add_le ((z:ℝ)/2^b-v) v).trans (add_le_add herr hmag)
      rw [sub_add_cancel,abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^b)] at hh
      have hb := (div_le_iff₀ (by positivity : 0<(2:ℝ)^b)).mp hh
      rw [add_mul,div_mul_cancel₀ _ (by positivity)] at hb
      change z.natAbs≤_
      have hh' : (z.natAbs:ℝ)≤(2:ℝ)^(b+2*(PhysicalTreeMagnitude.vertexBits n L*n))+1 := by
        simpa only [Nat.cast_natAbs,Int.cast_abs,pow_add,add_comm,mul_comm] using hb
      exact_mod_cast hh'

theorem prefix_bound {A : Type} (f : A → ℤ) (N : ℕ) (select : ℕ → A) (M : ℕ)
    (h : ∀ i,(f (select i)).natAbs≤M) (a : ℤ) :
    (scan (fun i => f (select i)) N a).natAbs≤a.natAbs+N*M := by
  induction N generalizing a with
  | zero => simp [scan]
  | succ N ih =>
    rw [scan]
    have H := ih (a+f (select N))
    have hh := Int.natAbs_add_le a (f (select N))
    have hx := h N
    rw [Nat.succ_mul]; omega

def cell {n} (p : Momenta) (r : Fin n) (b i : ℕ) :=
  if h : i<steps r then item p r b ((layout r).symm ⟨i,h⟩) else 0

theorem evaluates {n} (p : Momenta) (r : Fin n) (b : ℕ) :
    scan (cell p r b) (steps r) 0=run p r b := agrees p r b

theorem accumulator_bits {n L} (p : Fin n → RationalMomentumHeight.Q4) (hp : ∀ i,RationalMomentumHeight.Height L (p i))
    (hn : ∀ i,RationalMomentumHeight.dot (p i) (p i)=0) (hne : ∀ i,p i≠0)
    (r : Fin n) (b start count : ℕ) (hc : count≤steps r) :
    let z := scan (fun i => cell (encoded p) r b (start+i)) count 0
    (Turing.MultiTapeTM.encIntBin z).length≤StreamingScalarEvaluator.guard n+b+2*(PhysicalTreeMagnitude.vertexBits n L*n)+3 := by
  let E := b+2*(PhysicalTreeMagnitude.vertexBits n L*n)
  have hbound (i : ℕ) : (cell (encoded p) r b i).natAbs≤2^E+1 := by
    unfold cell; split
    · exact item_bound p hp hn hne r b _
    · simp
  have hh := prefix_bound (cell (encoded p) r b) count (fun i => start+i) (2^E+1)
    (fun i => hbound _) 0
  simp only [Int.natAbs_zero,zero_add] at hh
  have hamb : count*(2^E+1)≤2^(StreamingScalarEvaluator.guard n+E+1) := by
    rw [pow_succ,pow_add (2:ℕ) (StreamingScalarEvaluator.guard n) E]
    have hs := hc.trans (steps_le r)
    have hy : 2^E+1≤2^E*2 := by have := Nat.one_le_two_pow (n:=E); omega
    exact (Nat.mul_le_mul hs hy).trans_eq (Nat.mul_assoc _ _ _).symm
  have hb := hh.trans hamb
  dsimp only
  rw [Turing.MultiTapeTM.length_encIntBin]
  have hw := Nat.size_le.mpr (show (scan (fun i => cell (encoded p) r b (start+i)) count 0).natAbs<
      2^(StreamingScalarEvaluator.guard n+E+1+1) by rw [pow_succ]; have := Nat.one_le_two_pow (n:=StreamingScalarEvaluator.guard n+E+1); omega)
  unfold E at hw; omega

end Color.StreamingAccumulator
