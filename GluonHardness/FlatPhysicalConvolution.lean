import GluonHardness.PhysicalAddressRuntime

namespace Color.FlatPhysicalConvolution
open PhysicalRadixAddress ColoredArrayConvolution ColoredTransformTable ColoredRankedConvolution
open ColoredTableMachine ColoredRegisterSchedule ColoredRegisterConvolution
set_option maxHeartbeats 1300000
variable {n : ℕ} {R : Type}
abbrev Block (n : ℕ) (R : Type) := Vector R (17^n)
abbrev Blocks (n : ℕ) (R : Type) := Vector (Block n R) (2*n+6)

def slotId : Slot n → Fin (2*n+6)
  | .input false => ⟨0,by omega⟩
  | .input true => ⟨1,by omega⟩
  | .accumulator => ⟨2,by omega⟩
  | .output => ⟨3,by omega⟩
  | .rank false i => ⟨4+i.val,by omega⟩
  | .rank true i => ⟨5+n+i.val,by omega⟩

private def decodeSlot (m k : ℕ) : Slot m :=
  if k=0 then .input false else if k=1 then .input true else if k=2 then .accumulator else if k=3 then .output
  else if k<5+m then .rank false ⟨(k-4)%(m+1),Nat.mod_lt _ (by omega)⟩
  else .rank true ⟨(k-(5+m))%(m+1),Nat.mod_lt _ (by omega)⟩

private theorem decodeId (s : Slot n) : decodeSlot n (slotId s).val=s := by
  cases s with
  | input b => cases b <;> rfl
  | accumulator | output => rfl
  | rank b i =>
    have hi := i.isLt
    cases b <;> simp [decodeSlot,slotId,Nat.mod_eq_of_lt hi,show 4+i.val<5+n by omega,
      show 4+i.val≠1 by omega,show 4+i.val≠2 by omega,show 4+i.val≠3 by omega,
      show 5+n+i.val≠1 by omega,show 5+n+i.val≠2 by omega,show 5+n+i.val≠3 by omega]

theorem slot_injective : Function.Injective (@slotId n) := by
  intro s t h
  simpa only [decodeId] using congrArg (fun a => decodeSlot n a.val) h

@[local simp] private theorem get_val {A : Type} {m} (v : Vector A m) (i : Fin m) : v.get i=v[i.val] := rfl

def address (x : Fin (17^n)) (i : Fin n) : Fin (17^n) :=
  ⟨erase x.val i.val,(Nat.sub_le ..).trans_lt x.isLt⟩

def pack (a : Table R 16 n) : Block n R := Vector.ofFn fun j => read n a ((index n).symm j)

def Fits (F : Blocks n R) (v : Memory R 16 n) : Prop := ∀ s x,
  (F.get (slotId s)).get (index n x)=read n (fetch v s) x

variable [Zero R] [Add R] [Mul R] [Sub R]

def flatCell (F : Blocks n R) (op : Instruction n) (a : Fin (17^n)) : R :=
  let get := fun s => (F.get (slotId s)).get a
  match op with
  | .zero => 0
  | .mask s k => if rank n a.val=k.val then get s else 0
  | .coordinate s i inv =>
    let v := get s
    if atDigit a.val i.val=0 then v else
      let w := (F.get (slotId s)).get (address a i)
      if inv then v-w else v+w
  | .productAdd i j => get .accumulator + get (.rank false i)*get (.rank true j)
  | .selectRank k => if rank n a.val=k.val then get .accumulator else get .output

theorem flatCell_eq {F : Blocks n R} {v : Memory R 16 n} (h : Fits F v) (op : Instruction n) (x : Word 16 n) :
    flatCell F op (index n x)=cell v op x := by
  have er (i : Fin n) : address (index n x) i=index n (Function.update x i none) := Fin.ext (erase_index x i)
  unfold Fits at h
  cases op with
  | zero => rfl
  | mask s k => simp only [flatCell,cell,rank_index,h]
  | coordinate s i inv =>
    cases inv <;> cases he : x i <;> simp only [flatCell,cell,ColoredCoordinatePasses.pass,at_index,he,er,h,digit,finSuccEquiv_symm_none,finSuccEquiv_symm_some,Fin.val_zero,Fin.val_succ,Nat.succ_ne_zero,↓reduceIte,Bool.false_eq_true]
  | productAdd i j => simp only [flatCell,cell,h,fetch]
  | selectRank k => simp only [flatCell,cell,rank_index,h,fetch]

def step (F : Blocks n R) (s : Slot n) (op : Instruction n) : Blocks n R :=
  F.set (slotId s).val (Vector.ofFn (flatCell F op)) (slotId s).isLt

theorem step_fits {F : Blocks n R} {v : Memory R 16 n} (h : Fits F v) (s : Slot n) (op : Instruction n) :
    Fits (step F s op) (write s op v) := by
  intro t x
  by_cases he : s=t
  · subst t; rw [read_write]
    simpa [step,get_val] using flatCell_eq h op x
  · have hh : (slotId s).val≠(slotId t).val := fun e => he (slot_injective (Fin.ext e))
    rw [write,fetch_other _ he]
    simpa [step,get_val,Vector.getElem_set_ne,hh,Ne.symm hh] using h t x

def execute (c : Code n) (F : Blocks n R) := c.foldl (fun v op => step v op.1 op.2) F

theorem execute_fits {F : Blocks n R} {v : Memory R 16 n} (h : Fits F v) (c : Code n) :
    Fits (execute c F) (ColoredRegisterSchedule.execute c v) := by
  induction c generalizing F v with
  | nil => exact h
  | cons a l ih => exact ih (step_fits h a.1 a.2)

def initial (a b : Block n R) : Blocks n R :=
  let z := Vector.replicate (17^n) (0:R)
  Vector.ofFn fun s => if s.val=0 then a else if s.val=1 then b else z

theorem initial_fits (a b : Table R 16 n) :
    Fits (initial (pack a) (pack b)) (ColoredRegisterConvolution.initial a b) := by
  intro s x
  cases s with
  | input side => cases side <;> simp [initial,pack,slotId,get_val,ColoredRegisterConvolution.initial,fetch]
  | rank side i =>
    have h0 : (slotId (.rank side i)).val≠0 := by cases side <;> simp [slotId] <;> omega
    have h1 : (slotId (.rank side i)).val≠1 := by cases side <;> simp [slotId] <;> omega
    simp only [initial,get_val,Vector.getElem_ofFn,h0,h1,if_false,Vector.getElem_replicate]
    cases side <;> simp [ColoredRegisterConvolution.initial,fetch]
  | accumulator | output => simp [initial,slotId,get_val,ColoredRegisterConvolution.initial,fetch]

def convolve (a b : Block n R) : Block n R :=
  (execute (program n) (initial a b)).get (slotId .output)

theorem convolve_eq (a b : Table R 16 n) : convolve (pack a) (pack b)=pack (convolution a b).result := by
  apply Vector.ext; intro j hj
  let k : Fin (17^n) := ⟨j,hj⟩
  have h := execute_fits (initial_fits a b) (program n) .output ((index n).symm k)
  simp only [Equiv.apply_symm_apply,fetch,ColoredRegisterSchedule.correct] at h
  simpa [convolve,pack,get_val,k] using h

end Color.FlatPhysicalConvolution
