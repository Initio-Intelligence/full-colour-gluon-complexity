import GluonHardness.MatrixUnitMHVEvaluator

/-! Field work for the dense evaluator. Each budget below charges a full
scan, including the entries masked by the color tests. The two eliminations
use their actual pivot-dependent work counts. -/
namespace MatrixUnitFieldWork
open Matrix Finset DensePivotDeterminant MatrixUnitMHVEvaluator MatrixUnitCycleKernel
open CycleRegulatorPolynomial FilteredCauchyFactors
variable {K : Type} [Field K] [DecidableEq K] {n q : ℕ}

def sampleRun (r : Fin n) (a b : Labels n q) (z : Fin n → K) (d : K) : K × ℕ :=
  let A := pack (regulated a b z d)
  let shifted := Vector.ofFn (fun i => z i+d)
  let l := left a b z (fun i => shifted[i])
  let v := right a b z (fun i => shifted[i])
  let scale := Vector.ofFn (fun i => l i*v i)
  let B := pack (Matrix.of (fun i j => (if i=j ∧ i≠r then 1 else 0)-scale[i]*(unpack A i j)^2))
  let u := run n A
  let w := run n B
  -- The two masked products and two erased products use at most ten operations
  -- per scanned index in total. The negative sign and final factors are charged per row.
  let factors := n+n*(10*n+4)
  let tables := 3*n^2+3*n^2
  (((if n%2=0 then 1 else -1):K)*u.1*w.1, factors+tables+u.2+w.2+2)

theorem sample_value (r : Fin n) (a b : Labels n q) (z : Fin n → K) (d : K) :
    (sampleRun r a b z d).1=sample r a b z d := by
  have hs : (-1:K)^n=if n%2=0 then 1 else -1 := by
    rw [←Nat.mod_add_div n 2,pow_add,pow_mul]
    have h := Nat.mod_lt n (by decide : 0<2)
    rcases (show n%2=0 ∨ n%2=1 by omega) with he | he <;> simp [he]
  simp [sampleRun,sample,hs,unpack_pack]

theorem sample_work (r : Fin n) (a b : Labels n q) (z : Fin n → K) (d : K) :
    (sampleRun r a b z d).2≤32*(n+1)^3 := by
  unfold sampleRun
  dsimp only
  generalize pack (regulated a b z d)=A
  generalize pack _=B
  have u := work A
  have w := work B
  nlinarith [Nat.zero_le (n^2),Nat.zero_le (n^3)]

def runAll (r : Fin n) (a b : Labels n q) (z : Fin n → K) : K × ℕ :=
  if ∀ c,count b c=count a c then
    let s := nodes z
    let samples := s.sort.map (fun t =>
      let d := (point t : K)
      let u := sampleRun r a b z d
      -- The denominator has at most n² off-diagonal factors. Each Lagrange
      -- factor uses a subtraction, reciprocal, negation and two products.
      (Qval z d*u.1*interpolationWeight s t,u.2+3*n^2+5*s.card+3))
    -- Charge both field subtractions and comparisons for every candidate/pair.
    let scan := candidateCount (Fin n)*(2*n^2+1)
    ((samples.map Prod.fst).sum/Qval z 0,
      (samples.map Prod.snd).sum+scan+3*n^2+2*q*n+1)
  else (0,2*q*n)

theorem value (r : Fin n) (a b : Labels n q) (z : Fin n → K) :
    (runAll r a b z).1=evaluate r a b z := by
  unfold runAll evaluate
  split
  · simp only [List.map_map,Function.comp_def,sample_value]
    congr 1
    rw [←List.sum_toFinset _ (Finset.sort_nodup _ _),Finset.sort_toFinset]
  · rfl

private theorem sum_bound {α : Type*} (l : List α) (f : α → ℕ) (b : ℕ)
    (h : ∀ x,f x≤b) : (l.map f).sum≤l.length*b := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,List.length_cons]; rw [Nat.succ_mul]; have := h i; omega

theorem total_work (r : Fin n) (a b : Labels n q) (z : Fin n → K) :
    (runAll r a b z).2 ≤ 130*(q+1)*(n+1)^5 := by
  have hc : candidateCount (Fin n) ≤ 2*(n+1)^2 := by
    simp only [candidateCount,degreeBound,Fintype.card_fin]
    have h := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have h' := Nat.sub_le (n*(n-1)) n
    nlinarith
  have hn : (nodes z).card ≤ 2*(n+1)^2 := by
    exact (node_count_le z).trans hc
  unfold runAll
  split
  · simp only [List.map_map,Function.comp_def]
    let L := nodes z
    have h := sum_bound L.sort (fun t => (sampleRun r a b z (point t)).2+3*n^2+5*L.card+3)
      (48*(n+1)^3) (by
        intro t
        have hs := sample_work r a b z (point t)
        dsimp [L]; nlinarith [Nat.zero_le (n^2),Nat.zero_le (n^3)])
    rw [Finset.length_sort] at h
    have hs := h.trans (Nat.mul_le_mul_right _ hn)
    have hscan := Nat.mul_le_mul_right (2*n^2+1) hc
    dsimp only [L] at hs
    calc
      _ ≤ 2*(n+1)^2*(48*(n+1)^3)+2*(n+1)^2*(2*n^2+1)+3*n^2+2*q*n+1 := by omega
      _ ≤ _ := by ring_nf; omega
  · dsimp
    ring_nf at *
    omega

end MatrixUnitFieldWork
