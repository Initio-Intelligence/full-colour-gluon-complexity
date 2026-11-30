import GluonHardness.PhysicalRankKernelCost

namespace Color.FlatKernelResources
open PhysicalRankKernelCost FlatRegisterCosts PhysicalCellBitCost PhysicalProgramPasses
open RankTableStack ColoredRegisterSchedule ColoredTableMachine FlatPhysicalConvolution
open Turing.MultiTapeTM
noncomputable def perRank (T : ℕ → ℕ) (n b B : ℕ) :=
  let cell := T (100*(n+1))+T (20*(b+B+2))+4*transfer n b B
  32*stageLimit*perBlock n b B cell (T (40*(n+b+B+4)))

theorem kernel_bound (T : ℕ → ℕ) (hT : Monotone T) (n b B : ℕ) (D : Prepared n b B) :
    (kernel T T T D).2≤17^n*((n+1)*perRank T n b B) := by
  let K := T (100*(n+1))+T (20*(b+B+2))+4*transfer n b B
  let H := T (40*(n+b+B+4))
  have hc (F : Mem n b B) (op : Instruction n) (a : Fin (17^n)) : cost T T F op a≤K :=
    Nat.add_le_add_right (Nat.add_le_add (hT (req_size op a)) (hT (arg_size F op a))) _
  have hm (F : Mem n b B) : (meter T T (program n) F).2≤6*(n+1)^2*17^n*K :=
    (meter_cost T T K hc (program n) F).trans
      ((Nat.mul_le_mul_right _ (instruction_count n)).trans_eq (by ring))
  have hl (op) (x y : BlockWord n b B) (a) : T (FlatRegisterCosts.enc (args op x y a)).length≤H :=
    hT (arg_length op x y a)
  have hr (e : Input → BlockWord n b B) (l : List Cmd) (s : List (BlockWord n b B)) :
      (FlatRegisterCosts.run T T T e l s).2≤l.length*(17^n*perBlock n b B K H) := by
    induction l generalizing s with
    | nil => simp [FlatRegisterCosts.run]
    | cons op l ih =>
      simp only [FlatRegisterCosts.run,List.length_cons,Nat.succ_mul l.length]
      exact (Nat.add_le_add (step_bound T T T K H hm hl op s) (ih _)).trans_eq (Nat.add_comm ..)
  have hk := charge T T T D _ (fun e l => hr e l [])
  apply hk.trans
  calc
    _ ≤ (n+1)*(32*stageLimit*(17^n*perBlock n b B K H)) := by gcongr; omega
    _ = _ := by unfold perRank; dsimp only [K,H]; ring

end Color.FlatKernelResources
