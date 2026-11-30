import GluonHardness.FlatPhysicalDriver

noncomputable section
namespace Color.FlatPhysicalTime
open Turing.MultiTapeTM FlatNativeRoutines FlatPhysicalDriver FlatResourceParameters
open BinaryScatteringPreparation FlatPreparedCells FlatInputTables PhysicalCellBitCost
open FlatKernelResources FlatRegisterCosts
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
attribute [local irreducible] FlatInputTables.blocks RankTableStack.sizeLimit

def factor (T : ℕ → ℕ) (n L k b B : ℕ) :=
  T (4*(n+L+k+1))+
  blocks.length*(T (size n L b B)+transfer n b B+5*n+Nat.card Key+1)+
  8*(T (8*(n*(54*L+135))+8*(n+b+B+5))+transfer n b B)+
  (n+1)*perRank T n b B+FlatDigitReadout.bound T n b B+T (4*(n+b+B+2))

theorem driver_cost (g : ℚ) (T : ℕ → ℕ) (hT : Monotone T) {n L}
    (p : Fin n → RationalMomentumHeight.Q4) (hp : ∀ i,RationalMomentumHeight.Height L (p i)) (r : Fin n) (k : ℕ) :
    let w := widths n L k
    (driver g T n L k (encoded p) r).2≤17^n*factor T n L k w.1 w.2 := by
  let b := (widths n L k).1
  let B := (widths n L k).2
  let bank := core T (block (encoded p) n b B)
  let read := FlatDigitReadout.run T T T r bank.1 (wave (encoded p) b B r)
  have H (z : ℕ) : z≤17^n*z := Nat.le_mul_of_pos_left _ (by positivity)
  have hw : (FlatResourceParameters.enc (n,L,k)).length≤4*(n+L+k+1) := by
    simp only [FlatResourceParameters.enc,length_encPair,encUnary_apply,List.length_replicate]; omega
  have hi := tables_bound T hT p hp b B
  have hh := wave_bound T hT p hp r b B
  have hc : bank.2≤17^n*((n+1)*perRank T n b B) := by
    dsimp only [bank]; rw [core_correct]; exact kernel_bound T hT ..
  have hd := FlatDigitReadout.run_time (T:=T) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    hT r bank.1 (wave (encoded p) b B r)
  have h₁ := (hT hw).trans (H _)
  have h₂ := hi.trans_eq (Nat.mul_left_comm blocks.length (17^n) _)
  have h₃ := hh.trans (H _)
  have h₅ := hd.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 16≤17) n))
  have h₆ := (hT (FlatRationalOutput.output_size n b B read.1)).trans (H _)
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃) hc) h₅) h₆).trans_eq
    (by change _=17^n*factor T n L k b B; unfold factor; simp only [Nat.mul_add])

theorem factor_mono (T : ℕ → ℕ) (hT : Monotone T) {n L k b B s w}
    (hn : n≤s) (hL : L≤s) (hk : k≤s) (hb : b≤w) (hB : B≤w) :
    factor T n L k b B≤factor T s s s w w := by
  unfold factor size perRank perBlock FlatDigitReadout.bound transfer
  generalize blocks.length = A
  generalize Nat.card Key = K
  generalize RankTableStack.stageLimit = R
  dsimp only
  gcongr <;> apply hT <;> gcongr

def overhead (T : ℕ → ℕ) (s : ℕ) := 17*factor T s s s (wordBound s) (wordBound s)

theorem overhead_poly (T : ℕ → ℕ) (hT : Cslib.PolynomiallyBounded T) : Cslib.PolynomiallyBounded (overhead T) := by
  have hw := wordBound_poly
  unfold overhead factor size perRank perBlock FlatDigitReadout.bound transfer
  generalize blocks.length = A
  generalize Nat.card Key = K
  generalize RankTableStack.stageLimit = R
  fun_prop

theorem total_time (g : ℚ) (T : ℕ → ℕ) (hT : Monotone T) {n L} (hn : 1≤n)
    (p : Fin n → RationalMomentumHeight.Q4) (hp : ∀ i,RationalMomentumHeight.Height L (p i)) (r : Fin n) (k : ℕ) :
    (driver g T n L k (encoded p) r).2≤17^(n-1)*overhead T (n+L+k) := by
  let s := n+L+k
  have h := widths_mono (n:=n) (L:=L) (k:=k) (s:=s) (by dsimp [s]; omega) (by dsimp [s]; omega) (by dsimp [s]; omega)
  have hm := factor_mono T hT (n:=n) (L:=L) (k:=k) (s:=s) (w:=wordBound s)
    (by dsimp [s]; omega) (by dsimp [s]; omega) (by dsimp [s]; omega)
    (h.1.trans (by unfold wordBound; omega)) (h.2.trans (by unfold wordBound; omega))
  exact ((driver_cost g T hT p hp r k).trans (Nat.mul_le_mul_left _ hm)).trans_eq (by
    rw [base hn,Nat.mul_assoc]; rfl)

end Color.FlatPhysicalTime
