import GluonHardness.FlatPhysicalTime
noncomputable section
namespace Color.FlatControllerBudget
open Turing.MultiTapeTM FlatRankSchedule FlatPassSchedule FlatPreparedCells
open FourGluonSeed SeparableTreeVertices RankTableStack ColoredRegisterSchedule PhysicalRadixAddress
open PhysicalCellRuntime PhysicalCellBitCost FlatPhysicalConvolution
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

def selectSize (n : ℕ) := 2*Nat.card Component+n+10
theorem select_size {n k} (hk : k≤n+2) (o : Component) (final : Bool) :
    (selectEnc (o,final,k)).length≤selectSize n := by
  have ho := length_encFinite_lt o
  simp only [selectSize,selectEnc,length_encPair,encUnary_apply,List.length_replicate]
  have hf : (encBool final).length=1 := rfl
  omega

def passSize (n : ℕ) := 6*(n+1)^2*(300*(n+1)+1)
theorem pass_size (n : ℕ) : (FlatPassSchedule.listEnc (code n)).length≤passSize n := by
  rw [←code_exact]
  have h (v : ColoredTableMachine.Slot n × ColoredTableMachine.Instruction n) :
      (cmdEnc (record v)).length≤150*(n+1) := by
    have hp := req_size v.2 (⟨0,by positivity⟩ : Fin (17^n))
    have hs := (slotId v.1).isLt
    simp only [reqEnc,cmdEnc,record,length_encPair,encUnary_apply,List.length_replicate] at hp ⊢
    omega
  have H := length_encList_le cmdEnc ((program n).map record) (b:=150*(n+1)) (by
    intro a ha; obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha; exact h v)
  rw [List.length_map] at H
  exact H.trans (by unfold passSize; nlinarith [Nat.mul_le_mul_right (300*(n+1)+1) (instruction_count n)])

theorem component_size {g : ℚ} {T : ℕ → ℕ} (hm : Monotone T)
    (hs : FlatNativeRoutines.Supports T (FlatNativeRoutines.routine g .commands))
    {n k} (hk : k≤n+2) (o : Component) (final : Bool) :
    (seqEnc (commands (o,final,k))).length≤T (selectSize n) := by
  obtain ⟨_,_,_,_,h⟩ := hs
  exact (h (o,final,k)).trans (hm (select_size hk o final))

end Color.FlatControllerBudget
