import GluonHardness.FlatNativeRoutines
import GluonHardness.FlatKernelResources

noncomputable section
namespace Color.FlatPhysicalDriver
open FourGluonSeed SeparableTreeVertices RankArrayProgram RankTableStack PhysicalRankKernelCost
open FlatRegisterCosts FlatPhysicalConvolution FlatInputTables BinaryScatteringPreparation
open BoundedRegisterEvaluator PreparedPhysicalEvaluator PhysicalRadixAddress
open Turing.MultiTapeTM PhysicalCellBitCost
variable {n b B : ℕ}

abbrev Tables (n b B : ℕ) := Input → BlockWord n b B

def env (q : Tables n b B) (v : Registers n b B) : Tables n b B
  | .current i => get v i
  | i => q i

def stage (T : ℕ → ℕ) (q : Tables n b B) (v : Registers n b B) (f : Component → Term) :=
  let e := env q v
  let out := make fun o => FlatRegisterCosts.run T T T e (compile (f o)) []
  (make (fun o => (get out o).1.headD (e .zero)),∑ o : Component,(get out o).2)

def ranks (T : ℕ → ℕ) (q : Tables n b B) : ℕ → Registers n b B × ℕ
  | 0 => (make (fun o => q (.current o)),0)
  | k+1 =>
    let prev := ranks T q k
    let next := stage T q prev.1 (fun o => updateTerm o (k+2))
    (next.1,prev.2+next.2)

def core (T : ℕ → ℕ) (q : Tables n b B) :=
  let prev := ranks T q (n-3)
  let next := stage T q prev.1 numeratorTerm
  (next.1,prev.2+next.2)

theorem core_correct (T : ℕ → ℕ) (p : Momenta) (n b B : ℕ) :
    let D := inputs B (prepared b n p)
    core T (block p n b B)=kernel T T T D := by
  let D := inputs B (prepared b n p)
  have he (v : Registers n b B) :
      env (block p n b B) v=FlatPhysicalRegisterProgram.env D v := by
    funext i; cases i <;> first | rfl | apply block_correct
  have hs (v : Registers n b B) (f : Component → Term) :
      stage T (block p n b B) v f=PhysicalRankKernelCost.stage T T T D v f := by
    simp only [stage,PhysicalRankKernelCost.stage,he]
  have hr (k : ℕ) : ranks T (block p n b B) k=iterate T T T D k := by
    induction k with
    | zero => simp only [ranks,PhysicalRankKernelCost.iterate,FlatPhysicalRegisterProgram.packBank,block_correct,load,D]
    | succ k ih => simp only [ranks,PhysicalRankKernelCost.iterate,ih,hs]
  simp only [core,kernel,hr,hs,D]

def waveCost (T : ℕ → ℕ) (p : Momenta) (r : Fin n) (b B : ℕ) :=
  ∑ h : Fin 2, ∑ μ : Fin 4, (T (waveEnc (((p,r.val),(h.val,μ.val)),b,B)).length+transfer n b B)

def driver (g : ℚ) (T : ℕ → ℕ) (n L k : ℕ) (p : Momenta) (r : Fin n) :=
  let w := FlatResourceParameters.widths n L k
  let b := w.1
  let B := w.2
  let bank := core T (block p n b B)
  let read := FlatDigitReadout.run T T T r bank.1 (wave p b B r)
  let arg := ((n,b),read.1.raw)
  (FlatRationalOutput.output g arg,
    T (FlatResourceParameters.enc (n,L,k)).length+FlatInputTables.cost T p n b B+
    waveCost T p r b B+bank.2+read.2+T (FlatRationalOutput.enc arg).length)

theorem driver_output (g : ℚ) (T : ℕ → ℕ) (n L k : ℕ) (p : Momenta) (r : Fin n) :
    let j := k+PhysicalRelativeEvaluation.floorBits n L
    (driver g T n L k p r).1=FlatRationalOutput.output g
      ((n,RoundedPhysicalEvaluator.precision n L j),(FlatPhysicalRegisterProgram.evaluate n L j p r).raw) := by
  simp only [driver,core_correct,FlatDigitReadout.run_value,kernel_value,FlatPhysicalRegisterProgram.evaluate,
    FlatPhysicalRegisterProgram.execute,FlatResourceParameters.widths]
  rfl

theorem wave_bound (T : ℕ → ℕ) (hT : Monotone T) {n L} (p : Fin n → RationalMomentumHeight.Q4)
    (hp : ∀ i,RationalMomentumHeight.Height L (p i)) (r : Fin n) (b B : ℕ) :
    waveCost T (encoded p) r b B≤8*(T (8*(n*(54*L+135))+8*(n+b+B+5))+transfer n b B) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun (h : Fin 2) _ => Finset.sum_le_sum (s:=Finset.univ)
    (fun (μ : Fin 4) _ => Nat.add_le_add_right (hT (wave_size p hp r h μ b B)) (transfer n b B)))
  simpa only [waveCost,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,←Nat.mul_assoc]
    using h

end Color.FlatPhysicalDriver
