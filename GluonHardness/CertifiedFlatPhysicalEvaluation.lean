import GluonHardness.FlatExecutableEvaluation
import GluonHardness.FlatLiveStorage

noncomputable section
namespace Color.CertifiedFlatPhysicalEvaluation
open FourGluonSeed (R4)
open PhysicalMHVFloor RationalPolarizationFrame FixedCouplingTreeMagnitude MultiSoftFiniteKinematics
open BinaryScatteringPreparation PreparedPhysicalEvaluator Turing.MultiTapeTM SourceCountingReduction
open RationalInterpolationRuntime FlatControllerBudget FlatNativeRoutines FlatMachineWorkspace
open FlatLiveStorage FlatResourceParameters FlatPhysicalDriver FlatPhysicalTime
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
attribute [local irreducible] FlatInputTables.blocks RankTableStack.sizeLimit

/-- One sweep of even a linear directory of prepared blocks, one scan of
both opcode streams and the copying of their addressed records fit here.
The same allowance can be used for counters, comparisons and loop control. -/
def routing (T : ℕ → ℕ) (n b B : ℕ) :=
  passSize n+(T (selectSize n)+selectSize n+4*(stride n b B+1))*(stride n b B+1)+1

/-- Generate the convolution stream once and at most one component stream
per component and rank. The charge includes their binary output. -/
def setup (T : ℕ → ℕ) (n : ℕ) :=
  T n+passSize n+(n+1)*32*(2*T (selectSize n)+selectSize n+1)

def time (g : ℚ) (T : ℕ → ℕ) (n L k : ℕ) (p : Momenta) (r : Fin n) :=
  let w := widths n L k
  (driver g T n L k p r).2*routing T n w.1 w.2+setup T n+arena T n L k w.1 w.2

def polynomial (T : ℕ → ℕ) (s : ℕ) :=
  overhead T s*routing T s (wordBound s) (wordBound s)+setup T s+storage T s

theorem polynomial_bound (T : ℕ → ℕ) (hT : Cslib.PolynomiallyBounded T) : Cslib.PolynomiallyBounded (polynomial T) := by
  have hw := wordBound_poly
  have h₁ := overhead_poly T hT
  have h₂ := storage_poly T hT
  unfold polynomial routing setup passSize selectSize stride
  generalize Nat.card SeparableTreeVertices.Component = I; generalize Nat.card FlatPreparedCells.Key = K
  generalize RankTableStack.stageLimit = Z; generalize FlatInputTables.blocks.length = D
  fun_prop

theorem time_bound (g : ℚ) (T : ℕ → ℕ) (hT : Monotone T) {n L} (hn : 1≤n)
    (p : Fin n → RationalMomentumHeight.Q4) (ht : ∀ i,RationalMomentumHeight.Height L (p i)) (r : Fin n) (k : ℕ) :
    time g T n L k (encoded p) r≤17^(n-1)*polynomial T (n+L+k) := by
  let s := n+L+k
  have hN : n≤s := by dsimp [s]; omega
  have hL : L≤s := by dsimp [s]; omega
  have hK : k≤s := by dsimp [s]; omega
  have ⟨hb,hB⟩ := widths_mono hN hL hK
  have h₁ : (widths n L k).1≤wordBound s := hb.trans (by unfold wordBound; omega)
  have h₂ : (widths n L k).2≤wordBound s := hB.trans (by unfold wordBound; omega)
  have hr : routing T n (widths n L k).1 (widths n L k).2≤routing T s (wordBound s) (wordBound s) := by
    unfold routing passSize selectSize stride
    generalize RankTableStack.stageLimit = Z; generalize FlatInputTables.blocks.length = D
    generalize Nat.card SeparableTreeVertices.Component = I; generalize Nat.card FlatPreparedCells.Key = K
    gcongr <;> apply hT <;> gcongr
  have hs : setup T n≤setup T s := by unfold setup passSize selectSize; gcongr <;> apply hT <;> gcongr
  have h₃ := Nat.mul_le_mul (total_time g T hT hn p ht r k) hr
  have h₄ := hs.trans (Nat.le_mul_of_pos_left (setup T s) (by positivity : 0<17^(n-1)))
  have h₅ := total_space T hT (L:=L) (k:=k) hn
  apply (Nat.add_le_add (Nat.add_le_add h₃ h₄) h₅).trans_eq
  unfold polynomial; rw [Nat.mul_add,Nat.mul_add,Nat.mul_assoc]

theorem physical_output (g : ℚ) {m L} (p : Leg m → RationalMomentumHeight.Q4)
    (ht : ∀ i,RationalMomentumHeight.Height L (p i)) (hn : ∀ i,RationalMomentumHeight.dot (p i) (p i)=0)
    (r : Leg m) (k : ℕ) (E : Leg m → Fin 2 → R4)
    (hc : AllChannelsNonzero (fun i => liftQ (p i))) (hcons : ∑ i,liftQ (p i)=0)
    (hE : TreeInclusiveBasis.PhysicalBasis (fun i => liftQ (p i)) E) :
    let z := FlatExecutableEvaluation.evaluate g (4+m) L k (encoded p) r
    let S := helicityNorm g (fun i => liftQ (p i)) E r
    z.2≠0 ∧ |(value z:ℝ)-S|≤(1/2:ℝ)^k*S := by
  let v := fun i => liftQ (p i)
  have hv (i) : FourGluonSeed.dot (v i) (v i)=0 := by change FourGluonSeed.dot (liftQ _) (liftQ _)=0; rw [dot_cast,hn]; norm_num
  have hne : ∀ i,p i≠0 := by
    intro i hi; apply hc.momenta_nonzero hv i; rw [hi]; funext μ; simp [liftQ]
  have he : helicityNorm g v E r=helicityNorm g v (pols p) r := by
    rw [FixedCouplingTreeMagnitude.factor,FixedCouplingTreeMagnitude.factor,
      TreeInclusiveBasis.squaredNorm_basis_independent v E (pols p) r hcons hv (hc.momenta_nonzero hv)
        hc.internal hE (physicalBasis p hn hne)]
  dsimp only
  rw [FlatExecutableEvaluation.evaluate_eq g (fun _ => 0),driver_output,show helicityNorm g (fun i => liftQ (p i)) E r=_ from he]
  exact FlatRationalOutput.relative g p ht hn r k hc hcons

/-- The fixed rational-coupling theorem in the indexed bit model. One
polynomial covers time and all storage for every physical input and precision. -/
theorem certified (g : ℚ) :
    ∃ T P : ℕ → ℕ, Monotone T ∧ Cslib.PolynomiallyBounded T ∧ Cslib.PolynomiallyBounded P ∧
      (∀ i,Supports T (routine g i)) ∧ ∀ {m L} (p : Leg m → RationalMomentumHeight.Q4)
      (_ht : ∀ i,RationalMomentumHeight.Height L (p i)) (_hn : ∀ i,RationalMomentumHeight.dot (p i) (p i)=0)
      (r : Leg m) (k : ℕ) (E : Leg m → Fin 2 → R4),
      let n := 4+m
      let w := widths n L k
      let v := fun i => liftQ (p i)
      let z := FlatExecutableEvaluation.evaluate g n L k (encoded p) r
      let S := helicityNorm g v E r
      AllChannelsNonzero v → (∑ i,v i)=0 → TreeInclusiveBasis.PhysicalBasis v E →
        z.2≠0 ∧ |(value z:ℝ)-S|≤(1/2:ℝ)^k*S ∧
        time g T n L k (encoded p) r≤17^(n-1)*P (n+L+k) ∧
        arena T n L k w.1 w.2≤17^(n-1)*P (n+L+k) := by
  obtain ⟨T,hM,hP,hs⟩ := common_clock g
  refine ⟨T,polynomial T,hM,hP,polynomial_bound T hP,hs,?_⟩
  intro m L p ht hn r k E n w v z S hc hcons hE
  obtain ⟨hd,he⟩ := physical_output g p ht hn r k E hc hcons hE
  have h := total_space T hM (L:=L) (k:=k) (by dsimp [n]; omega : 1≤n)
  exact ⟨hd,he,time_bound g T hM (n:=4+m) (by omega) p ht r k,h.trans (Nat.mul_le_mul_left _
    (by unfold polynomial; omega))⟩

end Color.CertifiedFlatPhysicalEvaluation
