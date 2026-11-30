import GluonHardness.FlatControllerBudget

noncomputable section
namespace Color.FlatMachineWorkspace
open Turing.MultiTapeTM BinaryScatteringPreparation FlatNativeRoutines FlatControllerBudget
open PhysicalCellBitCost PhysicalCellRuntime PhysicalProgramPasses FlatRegisterCosts RankTableStack
open FlatInputTables FlatPreparedCells FlatReadoutCost FlatReadoutAddress FlatDigitReadout
open BoundedPhysicalScalars ColoredTableMachine
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

/-- Encoded arguments at the call sites of the indexed program. -/
inductive Issued {n : ℕ} (p : Momenta) (r : Fin n) (L k b B : ℕ) : Operation → ℕ → Prop
  | widths : Issued p r L k b B .widths (FlatResourceParameters.enc (n,L,k)).length
  | passes : Issued p r L k b B .passes (encUnary n).length
  | commands (o : SeparableTreeVertices.Component) (f : Bool) (j : ℕ) (hj : j≤n+2) :
      Issued p r L k b B .commands (FlatRankSchedule.selectEnc (o,f,j)).length
  | inputCell (a : Fin (17^n)) (i : Input) :
      Issued p r L k b B .inputCell (queryEnc (((p,n,a.val),b,B),key i)).length
  | wave (h : Fin 2) (i : Fin 4) :
      Issued p r L k b B .wave (waveEnc (((p,r.val),(h.val,i.val)),b,B)).length
  | pointer (op : Instruction n) (a : Fin (17^n)) :
      Issued p r L k b B .pointer (reqEnc ((n,desc op),a.val)).length
  | arithmetic (F : Mem n b B) (op : Instruction n) (a : Fin (17^n)) :
      Issued p r L k b B .arithmetic (argEnc (PhysicalCellBitCost.args F op a)).length
  | localCell (op : RankTableStack.Op) (x y : BlockWord n b B) (a : Fin (17^n)) :
      Issued p r L k b B .localCell (FlatRegisterCosts.enc (FlatRegisterCosts.args op x y a)).length
  | readPlan (c : Fin n → Fin 16) :
      Issued p r L k b B .readPlan (FlatReadoutAddress.enc (digits c,r.val)).length
  | leaf (e j : Fin 4 → Word b B) :
      Issued p r L k b B .leaf (valueEnc ((b,B),(raw4 e,raw4 j))).length
  | plus (x y : Word b B) : Issued p r L k b B .plus (plusEnc ((b,B),x.raw,y.raw)).length
  | output (x : Word b B) : Issued p r L k b B .output (FlatRationalOutput.enc ((n,b),x.raw)).length

def argumentLimit (n L k b B : ℕ) := 4*(n+L+k+1)+n+selectSize n+size n L b B+
  (8*(n*(54*L+135))+8*(n+b+B+5))+100*(n+1)+20*(b+B+2)+40*(n+b+B+4)+
  20*(n+1)+40*(b+B+3)+10*(b+B+2)+4*(n+b+B+2)

theorem issued_size {n L k b B} (p : Fin n → RationalMomentumHeight.Q4)
    (hp : ∀ i,RationalMomentumHeight.Height L (p i)) (r : Fin n) {i m}
    (q : Issued (encoded p) r L k b B i m) : m≤argumentLimit n L k b B := by
  unfold argumentLimit
  cases q with
  | widths => simp only [FlatResourceParameters.enc,length_encPair,encUnary_apply,List.length_replicate]; omega
  | passes => simp only [encUnary_apply,List.length_replicate]; omega
  | commands o f j hj => have := select_size hj o f; omega
  | inputCell a i => have := query_size p hp a b B (key i); omega
  | wave h i => have := wave_size p hp r h i b B; omega
  | pointer op a => have := req_size op a; omega
  | arithmetic F op a => have := arg_size F op a; omega
  | localCell op x y a => have := arg_length op x y a; omega
  | readPlan c => have := pointer_size r c; omega
  | leaf e j => have := value_size e j; omega
  | plus x y => have := plus_size x y; omega
  | output x => have := FlatRationalOutput.output_size n b B x; omega

theorem native_space (g : ℚ) (T : ℕ → ℕ) (hT : Monotone T) (hs : ∀ i,Supports T (routine g i))
    (i : Operation) : ∃ t s : ℕ → ℕ, ComputableInTimeAndSpaceOfLength
      (routine g i).run (routine g i).input (routine g i).output t s ∧
      ∀ {n L k b B} (p : Fin n → RationalMomentumHeight.Q4) (_ : ∀ j,RationalMomentumHeight.Height L (p j))
        (r : Fin n) (m : ℕ), Issued (encoded p) r L k b B i m →
        t m≤T (argumentLimit n L k b B) ∧ s m≤T (argumentLimit n L k b B) := by
  obtain ⟨t,s,hm,h,_⟩ := hs i
  refine ⟨t,s,hm,?_⟩; intro n L k b B p hp r m q
  have H := hT (issued_size p hp r q)
  exact ⟨((h m).1).trans H,((h m).2).trans H⟩

end Color.FlatMachineWorkspace
