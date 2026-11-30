import GluonHardness.FlatPhysicalConvolution

namespace Color.PhysicalCellRuntime
open Turing.MultiTapeTM PhysicalRadixAddress FlatPhysicalConvolution
open ColoredTableMachine BoundedPhysicalScalars
set_option maxHeartbeats 1300000
abbrev Op := (ℕ×ℕ)×(ℕ×ℕ)
abbrev opEnc := encPair (encPair encUnary encUnary) (encPair encUnary encUnary)
abbrev Request := (ℕ×Op)×ℕ
abbrev reqEnc := encPair (encPair encUnary opEnc) encNat
abbrev Pointer := ℕ×ℕ
abbrev ptrEnc := encPair encUnary encNat
abbrev Reads := (ℕ×Pointer)×(Pointer×Pointer)
abbrev readsEnc := encPair (encPair encUnary ptrEnc) (encPair ptrEnc ptrEnc)
abbrev Values := (ℤ×ℤ)×ℤ
abbrev valsEnc := encPair (encPair encIntBin encIntBin) encIntBin

def desc {n : ℕ} : Instruction n → Op
  | .zero => ((0,0),(0,0))
  | .mask s k => ((1,(slotId s).val),(k.val,0))
  | .coordinate s i inv => ((if inv then 3 else 2,(slotId s).val),(i.val,0))
  | .productAdd i j => ((4,2),((slotId (.rank false i)).val,(slotId (.rank true j)).val))
  | .selectRank k => ((5,0),(k.val,0))

/-- Tag zero writes zero, one copies, two adds, three subtracts, and four
multiplies the second and third inputs before adding the first input. -/
def requests (t : Request) : Reads :=
  let n := t.1.1
  let op := t.1.2
  let a := t.2
  let g := op.1.1
  let s := op.1.2
  let k := op.2.1
  let j := op.2.2
  let single := fun (v : ℕ) (reg : ℕ) => ((v,(reg,a)),((reg,a),(reg,a)))
  if g=0 then single 0 0 else
  if g=1 then single (if rank n a=k then 1 else 0) s else
  if g=4 then ((4,(2,a)),((k,a),(j,a))) else
  if g=5 then single 1 (if rank n a=k then 2 else 3) else
  if atDigit a k=0 then single 1 s else ((g,(s,a)),((s,erase a k),(s,a)))

def arithmetic (b B gate : ℕ) (v : Values) : ℤ :=
  let x := v.1.1
  let y := v.1.2
  let z := v.2
  if gate=0 then 0 else if gate=1 then x else
  if gate=2 then (clip b B (x+y)).raw else if gate=3 then (clip b B (x-y)).raw
  else (clip b B (x+(clip b B ((y*z)/2^b)).raw)).raw

theorem request_time : ComputableInPolyTime requests reqEnc readsEnc := by
  have nr : ComputableInPolyTime (fun t : Request => rank t.1.1 t.2) reqEnc encUnary := by
    have h := rank_time.comp
      ((show ComputableInPolyTime (fun t : Request => t.1.1) reqEnc encUnary by fun_prop).prod
       (show ComputableInPolyTime (fun t : Request => t.2) reqEnc encNat by fun_prop)); exact h
  have ha : ComputableInPolyTime (fun t : Request => t.2) reqEnc encNat := by fun_prop
  have hi : ComputableInPolyTime (fun t : Request => t.1.2.2.1) reqEnc encUnary := by fun_prop
  have he := erase_time ha hi
  have hd := digit_time ha hi
  have test := ComputableTidilyInPolyTime.decide_eq' hd.tidy
    (show ComputableTidilyInPolyTime (fun _ : Request => 0) reqEnc encNat from .const _)
  have ht := ComputableInPolyTime.of_tidy test
  unfold requests; dsimp only; fun_prop

@[fun_prop] theorem clip_time {α : Type} {E : α ↪ List Bool} {b B : α → ℕ} {z : α → ℤ}
    (hb : ComputableInPolyTime b E encUnary) (hB : ComputableInPolyTime B E encUnary) (hz : ComputableInPolyTime z E encIntBin) :
    ComputableInPolyTime (fun a => (clip (b a) (B a) (z a)).raw) E encIntBin := by
  have h := clip_polytime.comp ((hb.prod hB).prod hz); exact h

theorem arithmetic_time : ComputableInPolyTime (fun t : ((ℕ×ℕ)×ℕ)×Values => arithmetic t.1.1.1 t.1.1.2 t.1.2 t.2)
    (encPair (encPair (encPair encUnary encUnary) encUnary) valsEnc) encIntBin := by
  unfold arithmetic; dsimp only; fun_prop

def peek {n b B} (F : Blocks n (Word b B)) (p : Pointer) :=
  if h : p.1<2*n+6 ∧ p.2<17^n then F[p.1][p.2].raw else 0

theorem peek_at {n b B} (F : Blocks n (Word b B)) (s : Slot n) (a : Fin (17^n)) :
    peek F ((slotId s).val,a.val)=((F.get (slotId s)).get a).raw := by
  simp only [peek,dif_pos (show (slotId s).val<2*n+6 ∧ a.val<17^n from ⟨(slotId s).isLt,a.isLt⟩)]
  rfl

def cell {n b B} (F : Blocks n (Word b B)) (op : Instruction n) (a : Fin (17^n)) :=
  let r := requests ((n,desc op),a.val)
  arithmetic b B r.1.1 ((peek F r.1.2,peek F r.2.1),peek F r.2.2)

theorem cell_eq {n b B} (F : Blocks n (Word b B)) (op : Instruction n) (a : Fin (17^n)) :
    cell F op a=(flatCell F op a).raw := by
  have h0 : (0 : Word b B).raw=0 := by
    change max (-limit b B) (min (limit b B) 0)=0
    have h : 0≤limit b B := by unfold limit; positivity
    omega
  have ha (s : Slot n) (i : Fin n) : peek F ((slotId s).val,erase a.val i.val)=
      ((F.get (slotId s)).get (address a i)).raw := peek_at F s (address a i)
  have h2 := peek_at F (.accumulator) a
  have h3 := peek_at F (.output) a
  change peek F (2,a.val)=_ at h2; change peek F (3,a.val)=_ at h3
  cases op with
  | zero => simp [cell,desc,requests,arithmetic,flatCell,h0]
  | mask s k => by_cases he : rank n a.val=k.val <;> simp [cell,desc,requests,arithmetic,flatCell,he,h0,peek_at]
  | coordinate s i inv =>
    cases inv <;> by_cases he : atDigit a.val i.val=0 <;>
      simp [cell,desc,requests,arithmetic,flatCell,he,peek_at,ha] <;> rfl
  | productAdd i j =>
    simp [cell,desc,requests,arithmetic,flatCell,h2,peek_at]; rfl
  | selectRank k => by_cases he : rank n a.val=k.val <;> simp [cell,desc,requests,arithmetic,flatCell,he,h2,h3]

end Color.PhysicalCellRuntime
