import GluonHardness.PhysicalScalarFactors
import GluonHardness.ScalarTermCounter
import GluonHardness.ScalarMonomialMagnitude

namespace Color.StreamingScalarEvaluator
open TreeScalarMonomials ScalarTermCounter PhysicalScalarFactors InclusiveScalarMonomials
open BinaryScatteringPreparation ScalarProductField FourGluonSeed RationalPolarizationFrame

/-- Descending counter with a single signed integer accumulator. -/
def scan (f : ℕ → ℤ) : ℕ → ℤ → ℤ
  | 0,a => a
  | k+1,a => scan f k (a+f k)

theorem scan_eq (f : ℕ → ℤ) (k : ℕ) (a : ℤ) : scan f k a=a+∑ x ∈ Finset.range k,f x := by
  induction k generalizing a with
  | zero => simp [scan]
  | succ k ih => rw [scan,ih,Finset.sum_range_succ]; ring

def finiteScan {k} (f : Fin k → ℤ) :=
  scan (fun x => if h : x<k then f ⟨x,h⟩ else 0) k 0

theorem finiteScan_eq {k} (f : Fin k → ℤ) : finiteScan f=∑ x,f x := by
  rw [finiteScan,scan_eq,zero_add,←Fin.sum_univ_eq_sum_range]
  simp only [dif_pos (Fin.isLt _)]

def termScan {n} (r : Fin n) (f : Term r → ℤ) :=
  scan (fun x => (ScalarTermCounter.decode r x).elim 0 f) (limit r) 0

theorem termScan_eq {n} (r : Fin n) (f : Term r → ℤ) : termScan r f=∑ j,f j := by
  rw [termScan,scan_eq,zero_add,scan_sum]

def colors {n k : ℕ} (f : (Fin n → Fin k) → ℤ) :=
  finiteScan (fun a => f (finFunctionFinEquiv.symm a))

theorem colors_eq {n k : ℕ} (f : (Fin n → Fin k) → ℤ) : colors f=∑ z,f z := by
  rw [colors,finiteScan_eq]; exact Equiv.sum_comp finFunctionFinEquiv.symm f

def integer {n} (p : Momenta) (r : Fin n) (b : ℕ) (j : Index r) :=
  BinaryQuadraticRounding.approximate b (toPair (scalar p r j))

def run {n} (p : Momenta) (r : Fin n) (b : ℕ) :=
  colors (fun h => colors (fun c => termScan r (fun s => termScan r (fun t => integer p r b (h,c,s,t)))))

theorem run_eq {n} (p : Momenta) (r : Fin n) (b : ℕ) : run p r b=∑ j : Index r,integer p r b j := by
  simp only [run,colors_eq,termScan_eq,Fintype.sum_prod_type]

def guard (n : ℕ) := 4*n*(n+3).size+24*n+4

theorem guard_count {n} (r : Fin n) : Fintype.card (Index r)≤2^(guard n) := by
  apply (full_count r).trans
  have h := Nat.pow_le_pow_left (Nat.lt_size_self (n+3)).le (2*n)
  calc
    _ ≤ 16^n*(((2^(n+3).size)^(2*n))*(4*32^(2*n)))^2 := by gcongr
    _ = 2^(guard n) := by
      rw [show (16:ℕ)=2^4 by decide,show (32:ℕ)=2^5 by decide,show (4:ℕ)=2^2 by decide]
      simp only [←pow_mul,←pow_add,mul_pow]
      congr 1; unfold guard; ring

theorem error {n} (p : Fin n → RationalMomentumHeight.Q4) (r : Fin n) (b : ℕ) :
    |DyadicCircuitEvaluation.decode b (run (encoded p) r b)-
      TreeInclusiveObservable.squaredNorm (fun i => liftQ (p i)) (fun i a => liftQ (frame (p i) a)) r|≤
      (Fintype.card (Index r):ℝ)/(2:ℝ)^b := by
  rw [run_eq,inclusive]
  unfold DyadicCircuitEvaluation.decode
  simp only [Int.cast_sum,Finset.sum_div,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j : Index r,1/(2:ℝ)^b := Finset.sum_le_sum (fun j _ => rounded p r j b)
    _ = _ := by simp [div_eq_mul_inv]

theorem absolute {n} (p : Fin n → RationalMomentumHeight.Q4) (r : Fin n) (k : ℕ) :
    let b := guard n+k
    |DyadicCircuitEvaluation.decode b (run (encoded p) r b)-
      TreeInclusiveObservable.squaredNorm (fun i => liftQ (p i)) (fun i a => liftQ (frame (p i) a)) r|≤
      1/(2:ℝ)^k := by
  dsimp only; apply (error p r _).trans
  rw [pow_add]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h : (Fintype.card (Index r):ℝ)≤(2:ℝ)^(guard n) := by exact_mod_cast guard_count r
  simpa only [_root_.one_mul] using mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ)≤2^k)

end Color.StreamingScalarEvaluator
