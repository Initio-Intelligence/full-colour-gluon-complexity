import GluonHardness.MHVMomentumChart

noncomputable section
namespace Color.OrderedFeynmanCurrents
open FourGluonSeed TreeComplexAmplitude

def momentum (p : ℕ → R4) (b n : ℕ) := ∑ i∈Finset.range n,p (b+i)
def massSq (P : R4) : ℂ := (dot P P : ℝ)

theorem append (p : ℕ → R4) (b i j : ℕ) : momentum p b (i+j)=momentum p b i+momentum p (b+i) j := by
  unfold momentum; rw [Finset.sum_range_add]; simp [Nat.add_assoc]

def sumCuts (p : ℕ → R4) (b k : ℕ) (L R : Fin k → C4) : C4 :=
  ∑ j : Fin k,cubic (momentum p b (j.val+1)) (momentum p (b+j.val+1) (k-j.val)) (L j) (R j)

/-- Feynman-gauge ordered current in a common spinor reference. A block indexed
by k has k+1 external legs. All quartic contact terms vanish in this reference. -/
def current (p : ℕ → R4) (ε : ℕ → C4) (b : ℕ) : ℕ → C4
  | 0 => ε b
  | k+1 => (massSq (momentum p b (k+2)))⁻¹ • sumCuts p b (k+1)
      (fun j => current p ε b j.val) (fun j => current p ε (b+j.val+1) (k-j.val))
termination_by k => k
decreasing_by all_goals first | omega | exact Nat.lt_succ_of_le (Nat.sub_le _ _)

def positiveSource (p : ℕ → R4) (ε : ℕ → C4) (b k : ℕ) :=
  sumCuts p b k (fun j => current p ε b j.val) (fun j => current p ε (b+j.val+1) (k-j.val-1))

def mixedCuts (p : ℕ → R4) (ε : ℕ → C4) (p₀ : R4) (B : C4) (k : ℕ) (M : Fin k → C4) :=
  cubic p₀ (momentum p 0 (k+1)) B (current p ε 0 k)+
    ∑ j : Fin k,cubic (p₀+momentum p 0 (j.val+1)) (momentum p (j.val+1) (k-j.val))
      (M j) (current p ε (j.val+1) (k-j.val-1))

def mixedCurrent (p : ℕ → R4) (ε : ℕ → C4) (p₀ : R4) (B : C4) (k : ℕ) : C4 :=
  (massSq (p₀+momentum p 0 (k+1)))⁻¹ •
    mixedCuts p ε p₀ B k (fun j => mixedCurrent p ε p₀ B j.val)
termination_by k

def mixedSource (p : ℕ → R4) (ε : ℕ → C4) (p₀ : R4) (B : C4) (k : ℕ) :=
  mixedCuts p ε p₀ B k (fun j => mixedCurrent p ε p₀ B j.val)

theorem mixed_relation (p : ℕ → R4) (ε : ℕ → C4) (p₀ : R4) (B : C4) (k : ℕ) :
    mixedCurrent p ε p₀ B k=(massSq (p₀+momentum p 0 (k+1)))⁻¹ • mixedSource p ε p₀ B k := by
  rw [mixedCurrent,mixedSource]

end Color.OrderedFeynmanCurrents
