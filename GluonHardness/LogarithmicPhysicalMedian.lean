import GluonHardness.PhysicalMedianBatch

/-! A logarithmic schedule for the executable rational median on a shared
flat tape, with the concrete physical accuracy predicate and native cost. -/
namespace SourceCountingReduction.LogarithmicPhysicalMedian
open RationalInterpolationRuntime PhysicalAccuracyExtension Finset Cslib Turing.MultiTapeTM
attribute [local instance] Classical.propDecidable

def halfRepeats (queries : ℕ) := 6*(queries.size+2)

theorem repeat_bound (q : ℕ) : 2*halfRepeats q ≤ 12*(q.log2+3) := by
  have h : q.size ≤ q.log2+1 := Nat.size_le.mpr Nat.lt_log2_self
  unfold halfRepeats; omega

theorem budget (q : ℕ) : 3*q*8^(halfRepeats q) ≤ 9^(halfRepeats q) := by
  let k := q.size+2
  have h : 3*q ≤ 2^k := by
    dsimp [k]; rw [pow_add]; have := Nat.lt_size_self q; omega
  calc
    _ ≤ 2^k * (8^6)^k := by rw [←pow_mul]; exact Nat.mul_le_mul_right _ h
    _ = (2*8^6)^k := (mul_pow _ _ _).symm
    _ ≤ (9^6)^k := Nat.pow_le_pow_left (by decide) k
    _ = _ := (pow_mul _ _ _).symm

private theorem transfer {q b n : ℕ} (h : 9^(halfRepeats q)*b ≤ q*(8^(halfRepeats q)*n)) :
    3*b≤n := by
  let r := halfRepeats q
  apply (mul_le_mul_iff_right₀ (by positivity : 0<(9 : ℕ)^r)).mp
  calc
    9^r*(3*b)=3*(9^r*b) := by ring
    _ ≤ 3*(q*(8^r*n)) := Nat.mul_le_mul_left 3 h
    _ = (3*q*8^r)*n := by ring
    _ ≤ 9^r*n := Nat.mul_le_mul_right _ (budget q)

theorem fraction_batch {Q Ω : Type} [Fintype Q] [Fintype Ω] [DecidableEq Ω]
    (g : Q → Ω → Fraction) (hv : ∀ q s, (g q s).2≠0) (μ t : Q → ℝ)
    (hg : ∀ q,2*Fintype.card Ω≤3*(univ.filter (fun s => |(value (g q s) : ℝ)-μ q|≤t q)).card) :
    let r := halfRepeats (Fintype.card Q)
    3*(univ.filter (fun ω : Fin (2*r) → Ω => ∃ q,t q <
      |(value (ActualFractionMedian.median (List.ofFn (fun i => g q (ω i)))) : ℝ)-μ q|)).card ≤
        Fintype.card Ω^(2*r) :=
  transfer (ActualFractionMedianBatch.error_bound g hv μ t hg _)

theorem physical_batch {Q Ω : Type} [Fintype Q] [Fintype Ω] [DecidableEq Ω]
    (query : Q → SharedPhysicalQuery.Query) (g : Q → Ω → Fraction) (hv : ∀ q s,(g q s).2≠0)
    (hg : ∀ q,2*Fintype.card Ω≤3*(univ.filter (fun s => Accurate (query q) (g q s))).card) :
    let r := halfRepeats (Fintype.card Q)
    3*(univ.filter (fun ω : Fin (2*r) → Ω => ∃ q,
      ¬Accurate (query q) (ActualFractionMedian.median (List.ofFn (fun i => g q (ω i)))))).card ≤
      Fintype.card Ω^(2*r) :=
  transfer (PhysicalMedianBatch.error_bound query g hv hg _)

theorem halfRepeats_polytime : ComputableInPolyTime halfRepeats encNat encUnary := by
  unfold halfRepeats; fun_prop

def evaluate (F : SharedPhysicalQuery.Query × List Bool → Fraction)
    (z : (ℕ × ℕ × List Bool) × SharedPhysicalQuery.Query) : Fraction :=
  SeededPhysicalMedian.evaluate F ((halfRepeats z.1.1,z.1.2),z.2)

theorem evaluate_polytime (F : SharedPhysicalQuery.Query × List Bool → Fraction)
    (hF : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding) :
    ComputableInPolyTime (evaluate F)
      (encPair (encPair encNat (encPair encUnary encBits)) SharedPhysicalQueryRuntime.queryEncoding)
      fractionEncoding := by
  have h := SeededPhysicalMedian.evaluate_polytime F hF
  unfold evaluate
  apply h.comp
  unfold SeededPhysicalMedian.parametersEncoding
  have := halfRepeats_polytime
  fun_prop

theorem tape_batch_one_third {Q : Type} [Fintype Q]
    (F : SharedPhysicalQuery.Query × List Bool → Fraction) (query : Q → SharedPhysicalQuery.Query)
    (B : Nat)
    (hgood : ∀q,2*2^B≤3*(univ.filter (fun s : Fin B → Bool=>Accurate (query q) (F (query q,List.ofFn s)))).card) :
    let r := halfRepeats (Fintype.card Q)
    3*(univ.filter (fun tape : Fin (2*r*B) → Bool=>∃q,
      ¬Accurate (query q) (SeededPhysicalMedian.evaluate F ((r,B,List.ofFn tape),query q)))).card≤
        2^(2*r*B) := by
  classical
  dsimp only
  let r := halfRepeats (Fintype.card Q)
  let g (q : Q) (s : Fin B → Bool) := ActualFractionSanitize.sanitize (F (query q,List.ofFn s))
  have hg (q : Q) : 2*Fintype.card (Fin B → Bool)≤3*(univ.filter (fun s=>Accurate (query q) (g q s))).card := by
    have hc : (univ.filter (fun s : Fin B → Bool=>Accurate (query q) (F (query q,List.ofFn s)))).card≤
        (univ.filter (fun s : Fin B → Bool=>Accurate (query q) (g q s))).card := by
      apply card_le_card
      intro s hs
      exact mem_filter.mpr ⟨mem_univ _,PhysicalMedianAccuracy.sanitize_accurate _ _ (mem_filter.mp hs).2⟩
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    exact (hgood q).trans (Nat.mul_le_mul_left 3 hc)
  have hh := physical_batch query g (fun q s=>ActualFractionSanitize.valid _) hg
  have hc : (univ.filter (fun tape : Fin (2*r*B) → Bool=>∃q,
      ¬Accurate (query q) (SeededPhysicalMedian.evaluate F ((r,B,List.ofFn tape),query q)))).card=
    (univ.filter (fun blocks : Fin (2*r) → (Fin B → Bool)=>∃q,
      ¬Accurate (query q) (ActualFractionMedian.median (List.ofFn (fun i=>g q (blocks i)))))).card := by
    apply Finset.card_equiv BitString.blocksEquiv
    intro tape
    simp only [mem_filter,mem_univ,true_and,SeededMedianTapeSemantics.evaluate_ofFn,BitString.blocksEquiv_apply,g]
  change 3*(univ.filter (fun tape : Fin (2*r*B) → Bool=>∃q,
    ¬Accurate (query q) (SeededPhysicalMedian.evaluate F ((r,B,List.ofFn tape),query q)))).card≤_
  rw [hc]
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,←pow_mul,Nat.mul_comm B] using hh

#print axioms repeat_bound
#print axioms tape_batch_one_third
#print axioms evaluate_polytime
end SourceCountingReduction.LogarithmicPhysicalMedian
