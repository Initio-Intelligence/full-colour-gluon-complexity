import GluonHardness.FlatRegisterCosts
noncomputable section
namespace Color.PhysicalRankKernelCost
open FourGluonSeed SeparableTreeVertices RankArrayProgram RankTableStack
open FlatRegisterCosts FlatPhysicalRegisterProgram PhysicalCellBitCost BoundedPhysicalScalars
open Turing.MultiTapeTM
variable {n b B : ℕ}
abbrev Registers (n b B : ℕ) := Bank (BlockWord n b B)
abbrev Prepared (n b B : ℕ) := Data (BoundedPhysicalScalars.Word b B) 16 n

def stage (tr ta tl : ℕ → ℕ) (d : Prepared n b B) (v : Registers n b B) (terms : Component → Term) :=
  let e := env d v
  let results := make fun o => FlatRegisterCosts.run tr ta tl e (compile (terms o)) []
  (make (fun o => (get results o).1.headD (e .zero)),∑ o : Component,(get results o).2)

theorem stage_value (tr ta tl : ℕ → ℕ) (d : Prepared n b B) (v : Registers n b B) (terms : Component → Term) :
    (stage tr ta tl d v terms).1=stages d v terms := by
  apply bank_ext; intro o; simp [stage,stages,run_value]

def iterate (tr ta tl : ℕ → ℕ) (d : Prepared n b B) : ℕ → Registers n b B × ℕ
  | 0 => (packBank d.singleton,0)
  | k+1 =>
    let prev := iterate tr ta tl d k
    let next := stage tr ta tl d prev.1 (fun o => updateTerm o (k+2))
    (next.1,prev.2+next.2)

theorem iterate_value (tr ta tl : ℕ → ℕ) (d : Prepared n b B) (k : ℕ) :
    (iterate tr ta tl d k).1=loop d k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterate,stage_value,ih,loop]

def kernel (tr ta tl : ℕ → ℕ) (d : Prepared n b B) :=
  let prev := iterate tr ta tl d (n-3)
  let next := stage tr ta tl d prev.1 numeratorTerm
  (next.1,prev.2+next.2)

theorem kernel_value (tr ta tl : ℕ → ℕ) (d : Prepared n b B) :
    (kernel tr ta tl d).1=stages d (loop d (n-3)) numeratorTerm := by simp [kernel,stage_value,iterate_value]

theorem charge (tr ta tl : ℕ → ℕ) (d : Prepared n b B) (K : ℕ)
    (h : ∀ (e : Input → BlockWord n b B) code,(FlatRegisterCosts.run tr ta tl e code []).2≤code.length*K) :
    (kernel tr ta tl d).2≤(n-3+1)*(32*stageLimit*K) := by
  have hstage (v : Registers n b B) (terms : Component → Term) (lim : ∀ o,(compile (terms o)).length≤stageLimit) :
      (stage tr ta tl d v terms).2≤32*stageLimit*K := by
    unfold stage; simp only [get_make]
    have H := Finset.sum_le_sum (s:=Finset.univ) (fun (o : Component) _ =>
      (h (env d v) (compile (terms o))).trans (Nat.mul_le_mul_right K (lim o)))
    simpa only [Finset.sum_const,Finset.card_univ,show Fintype.card Component=32 by decide,nsmul_eq_mul,Nat.cast_id,Nat.mul_assoc] using H
  have hloop (k : ℕ) : (iterate tr ta tl d k).2≤k*(32*stageLimit*K) := by
    induction k with
    | zero => simp [iterate]
    | succ k ih => rw [iterate,Nat.succ_mul]; exact add_le_add ih (hstage _ _ (fun o => update_size o (k+2)))
  rw [kernel,Nat.succ_mul]; exact add_le_add (hloop _) (hstage _ _ fun o => (Nat.le_add_right _ 8).trans (numerator_size o))

/-- All ranked commands and convolution calls use the same fixed native bit
routines. Input banks are already resident. This endpoint includes the final
amputated numerator bank. -/
theorem kernel_time :
    ∃ (tr sr ta sa tl sl : ℕ → ℕ) (C d E e F h : ℕ),
      ComputableInTimeAndSpaceOfLength PhysicalCellRuntime.requests PhysicalCellRuntime.reqEnc PhysicalCellRuntime.readsEnc tr sr ∧
      ComputableInTimeAndSpaceOfLength arith argEnc encIntBin ta sa ∧
      ComputableInTimeAndSpaceOfLength localCell enc encIntBin tl sl ∧
      ∀ n b B (D : Prepared n b B),(kernel tr ta tl D).2≤
        (n-3+1)*(32*stageLimit*(17^n*perBlock n b B (bound C d E e n b B) (F*(40*(n+b+B+4)+1)^h))) := by
  obtain ⟨tr,sr,ta,sa,tl,sl,C,d,E,e,F,h,h₁,h₂,h₃,H⟩ := compiled_cost
  exact ⟨tr,sr,ta,sa,tl,sl,C,d,E,e,F,h,h₁,h₂,h₃,fun n b B D => charge tr ta tl D _ (fun env code => H n b B env code [])⟩

/-- Number of bits sufficient for all resident scalar tables, stack operands,
a fresh destination and all convolution scratch registers at any command. -/
theorem live_bits (d : Prepared n b B) (old : Bank (ColoredTransformTable.Table (BoundedPhysicalScalars.Word b B) 16 n))
    {terms : Component → Term} (hs : ∀ o,(compile (terms o)).length≤stageLimit)
    (o : Component) (a rest : List Cmd) (he : compile (terms o)=a++rest) :
    let stackSize := (FlatPhysicalRegisterProgram.stack (env d (packBank old)) a []).length
    (residentTables*17^n+2+(stackSize+1)*17^n+ColoredTableMachine.capacity 16 n)*(b+B+2)≤
      (residentTables+stageLimit+12)*(n+1)*17^n*(b+B+2) := by
  dsimp only
  have henv : env d (packBank old)=fun i => FlatPhysicalConvolution.pack (load d old i) := by
    funext i; cases i <;> simp [env,load,packBank]
  have hstack := stack_eq (load d old) a []
  rw [List.map_nil] at hstack
  rw [henv,hstack,List.length_map]
  exact Nat.mul_le_mul_right _ (pass_storage d old hs o a rest he)

end Color.PhysicalRankKernelCost
