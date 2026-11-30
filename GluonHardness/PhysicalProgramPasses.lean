import GluonHardness.FlatPhysicalRegisterProgram
import GluonHardness.PhysicalCellBitCost

namespace Color.PhysicalProgramPasses
open ColoredTableMachine ColoredRegisterSchedule RankTableStack RankArrayProgram
open BoundedPhysicalScalars FlatPhysicalConvolution PhysicalCellBitCost
open PhysicalRadixAddress PhysicalCellRuntime
set_option maxHeartbeats 1200000
variable {n b B : ℕ}
abbrev Mem (n b B : ℕ) := Blocks n (Word b B)

def meter (tr ta : ℕ → ℕ) : Code n → Mem n b B → Mem n b B × ℕ
  | [],F => (F,0)
  | (s,op)::l,F =>
    let next := meter tr ta l (FlatPhysicalConvolution.step F s op)
    (next.1,(∑ a : Fin (17^n),cost tr ta F op a)+next.2)

theorem meter_result (tr ta : ℕ → ℕ) (c : Code n) (F : Mem n b B) :
    (meter tr ta c F).1=FlatPhysicalConvolution.execute c F := by
  induction c generalizing F with
  | nil => rfl
  | cons op l ih => exact ih _

theorem meter_cost (tr ta : ℕ → ℕ) (K : ℕ) (hk : ∀ (F : Mem n b B) op a,cost tr ta F op a≤K)
    (c : Code n) (F : Mem n b B) :
    (meter tr ta c F).2≤c.length*(17^n*K) := by
  induction c generalizing F with
  | nil => simp [meter]
  | cons t l ih =>
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => hk F t.2 a)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    simp only [meter,List.length_cons,Nat.succ_mul]
    exact (add_le_add h (ih _)).trans_eq (Nat.add_comm ..)

def passCount (n : ℕ) : Cmd → ℕ
  | .apply .conv => (program n).length+3
  | _ => 1

theorem pass_limit (cmd : Cmd) : passCount n cmd≤6*(n+1)^2+3 := by
  cases cmd with
  | push => simp [passCount]
  | apply op => cases op <;> simp [passCount,instruction_count]

def commandCells (n : ℕ) (l : List Cmd) := (l.map (fun cmd => passCount n cmd*17^n)).sum

theorem command_bound (l : List Cmd) :
    commandCells n l≤l.length*((6*(n+1)^2+3)*17^n) := by
  induction l with
  | nil => simp [commandCells]
  | cons c l ih =>
    simp only [commandCells,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul l.length] at *
    exact (add_le_add (Nat.mul_le_mul_right _ (pass_limit c)) ih).trans_eq (Nat.add_comm ..)

def bankCells (n : ℕ) (terms : SeparableTreeVertices.Component → Term) :=
  (components.map (fun o => commandCells n (compile (terms o)))).sum

theorem bank_bound (terms : SeparableTreeVertices.Component → Term)
    (hs : ∀ o,(compile (terms o)).length≤stageLimit) :
    bankCells n terms≤32*stageLimit*((6*(n+1)^2+3)*17^n) := by
  have h (l : List SeparableTreeVertices.Component) :
      (l.map (fun o => commandCells n (compile (terms o)))).sum≤
        l.length*(stageLimit*((6*(n+1)^2+3)*17^n)) := by
    induction l with
    | nil => simp
    | cons o l ih =>
      have hh := (command_bound (n:=n) (compile (terms o))).trans (Nat.mul_le_mul_right _ (hs o))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul l.length]
      exact (add_le_add hh ih).trans_eq (Nat.add_comm ..)
  simpa only [bankCells,show components.length=32 by decide,Nat.mul_assoc] using h components

def ranks (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => ranks n k+bankCells n (fun o => updateTerm o (k+2))

theorem ranks_bound (t : ℕ) :
    ranks n t≤t*(32*stageLimit*((6*(n+1)^2+3)*17^n)) := by
  induction t with
  | zero => simp [ranks]
  | succ t ih =>
    simp only [ranks,Nat.succ_mul t]
    exact add_le_add ih (bank_bound _ (fun o => update_size o (t+2)))

def visits (n : ℕ) := ranks n (n-3)+bankCells n numeratorTerm

theorem visits_bound : visits n≤(n+1)*32*stageLimit*(6*(n+1)^2+3)*17^n := by
  have h₁ := ranks_bound (n:=n) (n-3)
  have h₂ := bank_bound (n:=n) numeratorTerm (fun o => (Nat.le_add_right _ 8).trans (numerator_size o))
  calc
    _ ≤ (n-3+1)*(32*stageLimit*((6*(n+1)^2+3)*17^n)) := (add_le_add h₁ h₂).trans_eq (by ring)
    _ ≤ (n+1)*(32*stageLimit*((6*(n+1)^2+3)*17^n)) := by gcongr; omega
    _ = _ := by ring

theorem convolution_machine :
    ∃ (tr sr ta sa : ℕ → ℕ) (C d E e : ℕ),
      Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength requests reqEnc readsEnc tr sr ∧
      Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength arith argEnc Turing.MultiTapeTM.encIntBin ta sa ∧
      ∀ (n b B : ℕ) (F : Mem n b B),
        (meter tr ta (program n) F).2≤6*(n+1)^2*17^n*bound C d E e n b B := by
  obtain ⟨tr,sr,ta,sa,C,d,E,e,_,_,hr,ha,h⟩ := machines
  refine ⟨tr,sr,ta,sa,C,d,E,e,hr,ha,fun n b B F => ?_⟩
  exact (meter_cost tr ta _ (fun F op a => h F op a) (program n) F).trans
    ((Nat.mul_le_mul_right _ (instruction_count n)).trans_eq (by ring))

end Color.PhysicalProgramPasses
