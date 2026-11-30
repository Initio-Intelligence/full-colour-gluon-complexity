import GluonHardness.PhysicalProgramPasses

namespace Color.FlatRegisterCosts
set_option maxHeartbeats 1400000
open Turing.MultiTapeTM RankTableStack FlatPhysicalConvolution PhysicalRadixAddress
open BoundedPhysicalScalars PhysicalProgramPasses PhysicalCellBitCost
variable {n b B : ℕ}
abbrev BlockWord (n b B : ℕ) := Block n (BoundedPhysicalScalars.Word b B)

/-- Parameter order is (rank/address, opcode/selected rank, precision/range,
left/right mantissas). All addresses and mantissas are binary. -/
abbrev Args := ((ℕ×ℕ)×(ℕ×ℕ))×((ℕ×ℕ)×(ℤ×ℤ))
abbrev enc := encPair (encPair (encPair encUnary encNat) (encPair encUnary encUnary))
  (encPair (encPair encUnary encUnary) (encPair encIntBin encIntBin))

def localCell (t : Args) : ℤ :=
  let x := t.2.2.1
  let y := t.2.2.2
  if t.1.2.1=0 then (clip t.2.1.1 t.2.1.2 (x+y)).raw
  else if t.1.2.1=1 then (clip t.2.1.1 t.2.1.2 ((x*y)/2^t.2.1.1)).raw
  else if rank t.1.1.1 t.1.1.2=t.1.2.2 then x else y

theorem local_time : ComputableInPolyTime localCell enc encIntBin := by
  have hr := rank_time.comp (show ComputableInPolyTime (fun t : Args => t.1.1) enc (encPair encUnary encNat) by fun_prop)
  unfold localCell; dsimp only; fun_prop

def descriptor (n : ℕ) : Op → ℕ×ℕ
  | .add => (0,0)
  | .mul => (1,0)
  | .select k => (2,min k (n+1))
  | .conv => (0,0)

def args (op : Op) (x y : BlockWord n b B) (a : Fin (17^n)) : Args :=
  (((n,a.val),descriptor n op),((b,B),((x.get a).raw,(y.get a).raw)))

theorem local_correct (op : Op) (h : op≠.conv) (x y : BlockWord n b B) (a : Fin (17^n)) :
    localCell (args op x y a)=((FlatPhysicalRegisterProgram.binary op x y).get a).raw := by
  have hs : rank n a.val≤n := (List.length_filter_le ..).trans_eq List.length_range
  cases op with
  | conv => contradiction
  | add | mul => simp [localCell,args,descriptor,FlatPhysicalRegisterProgram.binary,Vector.get] <;> rfl
  | select k =>
    have he : (rank n a.val=min k (n+1)) ↔ rank n a.val=k := by omega
    change (if rank n a.val=min k (n+1) then _ else _)=((Vector.ofFn (fun i : Fin (17^n) =>
      if rank n i.val=k then x.get i else y.get i))[a.val]).raw
    rw [Vector.getElem_ofFn]; simp only [he,Fin.eta]; split <;> rfl

theorem arg_length (op : Op) (x y : BlockWord n b B) (a : Fin (17^n)) :
    (enc (args op x y a)).length≤40*(n+b+B+4) := by
  have ha := index_bits a
  have hx := word_bits (x.get a)
  have hy := word_bits (y.get a)
  have hd : (descriptor n op).1≤2 ∧ (descriptor n op).2≤n+1 := by cases op <;> simp [descriptor]
  simp only [enc,args,length_encPair,encUnary_apply,List.length_replicate]; omega

def commandCost (tr ta tl : ℕ → ℕ) (op : Cmd) (s : List (BlockWord n b B)) : ℕ :=
  match op,s with
  | .push _,_ => 17^n*(2*transfer n b B)
  | .apply .conv,y::x::_ =>
      (meter tr ta (ColoredRegisterSchedule.program n) (initial x y)).2+(2*n+8)*17^n*transfer n b B
  | .apply op,y::x::_ => ∑ a : Fin (17^n),(tl (enc (args op x y a)).length+3*transfer n b B)
  | .apply _,_ => 0

def run (tr ta tl : ℕ → ℕ) (env : Input → BlockWord n b B) :
    List Cmd → List (BlockWord n b B) → List (BlockWord n b B) × ℕ
  | [],s => (s,0)
  | op::rest,s =>
    let next := run tr ta tl env rest (FlatPhysicalRegisterProgram.step env op s)
    (next.1,commandCost tr ta tl op s+next.2)

theorem run_value (tr ta tl : ℕ → ℕ) (env : Input → BlockWord n b B) (code : List Cmd) (s : List (BlockWord n b B)) :
    (run tr ta tl env code s).1=FlatPhysicalRegisterProgram.stack env code s := by
  induction code generalizing s with
  | nil => rfl
  | cons op rest ih => exact ih _

def perBlock (n b B conv localBound : ℕ) :=
  6*(n+1)^2*conv+(2*n+8)*transfer n b B+localBound+3*transfer n b B

theorem step_bound (tr ta tl : ℕ → ℕ) (K H : ℕ)
    (hc : ∀ F : Mem n b B,(meter tr ta (ColoredRegisterSchedule.program n) F).2≤6*(n+1)^2*17^n*K)
    (hl : ∀ op (x y : BlockWord n b B) a,tl (enc (args op x y a)).length≤H)
    (op : Cmd) (s : List (BlockWord n b B)) :
    commandCost tr ta tl op s≤17^n*perBlock n b B K H := by
  have lc (g : Op) (x y : BlockWord n b B) : (∑ a : Fin (17^n),(tl (enc (args g x y a)).length+3*transfer n b B))≤
      17^n*(H+3*transfer n b B) := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => Nat.add_le_add_right (hl g x y a) (3*transfer n b B))
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using hh
  cases op with
  | push i =>
    change 17^n*_≤17^n*_; apply Nat.mul_le_mul_left; unfold perBlock; omega
  | apply op =>
    cases s with
    | nil => cases op <;> exact Nat.zero_le _
    | cons y s => cases s with
      | nil => cases op <;> exact Nat.zero_le _
      | cons x rest =>
        cases op with
        | conv =>
          have hh := hc (initial x y)
          change _+_≤_; unfold perBlock
          exact (Nat.add_le_add_right hh _).trans (by ring_nf; omega)
        | add | mul | select =>
          apply (lc _ x y).trans; apply Nat.mul_le_mul_left; unfold perBlock; omega

theorem compiled_cost :
    ∃ (tr sr ta sa tl sl : ℕ → ℕ) (C d E e F h : ℕ),
      ComputableInTimeAndSpaceOfLength PhysicalCellRuntime.requests PhysicalCellRuntime.reqEnc PhysicalCellRuntime.readsEnc tr sr ∧
      ComputableInTimeAndSpaceOfLength arith argEnc encIntBin ta sa ∧
      ComputableInTimeAndSpaceOfLength localCell enc encIntBin tl sl ∧
      ∀ n b B (env : Input → BlockWord n b B) (code : List Cmd) (s : List (BlockWord n b B)),
        (run tr ta tl env code s).2≤code.length*(17^n*perBlock n b B (bound C d E e n b B) (F*(40*(n+b+B+4)+1)^h)) := by
  obtain ⟨tr,sr,ta,sa,C,d,E,e,h₁,h₂,hc⟩ := convolution_machine
  obtain ⟨tl,sl,hpoly,_,h₃⟩ := local_time
  obtain ⟨F,h,hF⟩ := Cslib.polynomiallyBounded_iff_le.mp hpoly
  refine ⟨tr,sr,ta,sa,tl,sl,C,d,E,e,F,h,h₁,h₂,h₃,?_⟩
  intro n b B env code s
  have hl (op) (x y : BlockWord n b B) (a) := (hF _).trans (Nat.mul_le_mul_left F (Nat.pow_le_pow_left
    (Nat.succ_le_succ (arg_length op x y a)) h))
  induction code generalizing s with
  | nil => simp [run]
  | cons op rest ih =>
    simp only [run,List.length_cons,Nat.succ_mul rest.length]
    exact (Nat.add_le_add (step_bound tr ta tl _ _ (hc n b B) hl op s) (ih _)).trans_eq (Nat.add_comm ..)

end Color.FlatRegisterCosts
