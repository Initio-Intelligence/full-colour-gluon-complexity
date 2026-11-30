import GluonHardness.PhysicalPostfixReadout
import GluonHardness.StreamingAccumulator

namespace Color.PostfixCounter
open FourGluonSeed DecoratedRadix PhysicalPostfixReadout DecoratedFactorStack
open Turing.MultiTapeTM BinaryScatteringPreparation StreamingScalarEvaluator
variable {n : ℕ}
def payload (n : ℕ) := (base n)^(2*n)
def span (n : ℕ) := (2*n+1)*payload n
def steps (n : ℕ) := ((2^n*8^n)*span n)*span n
abbrev State (n : ℕ) := (((Fin n → Fin 2)×(Fin n → ColorIndex))×Box n)×Box n

def layout (n : ℕ) : State n ≃ Fin (steps n) :=
  let box : Box n ≃ Fin (span n) := finProdFinEquiv
  ScalarTermCounter.combine (ScalarTermCounter.combine
    (ScalarTermCounter.combine finFunctionFinEquiv finFunctionFinEquiv) box) box

def value (p : Momenta) (r : Fin n) (b : ℕ) (v : State n) :=
  PhysicalPostfixReadout.cell (context p v.1.1.1 v.1.1.2) r b v.1.2 v.2
def evaluate (p : Momenta) (r : Fin n) (b : ℕ) :=
  finiteScan fun i => value p r b ((layout n).symm i)

theorem agrees (p : Momenta) (r : Fin n) (b : ℕ) :
    evaluate p r b=StreamingScalarEvaluator.run p r b := by
  rw [evaluate,finiteScan_eq,Equiv.sum_comp,←PhysicalPostfixReadout.agrees]
  simp only [Fintype.sum_prod_type,value]

abbrev Fields := ((List ℕ×List ℕ)×(ℕ×ℕ))×(ℕ×ℕ)
abbrev fieldEnc := encPair (encPair (encPair (encList encNat) (encList encNat)) (encPair encNat encNat))
  (encPair encNat encNat)
abbrev enc := encPair encUnary encNat

def fields (x : ℕ×ℕ) : Fields :=
  let n := x.1
  let B := span n
  let q := x.2/B
  let hc := q/B
  let box := fun i => (i/payload n,i%payload n)
  (((digits ((2,hc/8^n),n),digits ((8,hc%8^n),n)),box (q%B)),box (x.2%B))

def flatten (v : State n) : Fields :=
  (((List.ofFn (fun i => (v.1.1.1 i).val),List.ofFn (fun i => (v.1.1.2 i).val)),
     (v.1.2.1.val,v.1.2.2.val)),(v.2.1.val,v.2.2.val))

private theorem func_digits {d : ℕ} (i : Fin (d^n)) :
    digits ((d,i.val),n)=List.ofFn (fun j => (finFunctionFinEquiv.symm i j).val) := by
  apply List.ext_getElem
  · simp [digits]
  · intro j hj h; simp only [digits,List.getElem_map,List.getElem_range,List.getElem_ofFn,finFunctionFinEquiv_symm_apply_val]

theorem fields_exact (i : Fin (steps n)) : fields (n,i.val)=flatten ((layout n).symm i) := by
  let hx : Fin (2^n*8^n) × Fin (span n) := finProdFinEquiv.symm (finProdFinEquiv.symm i).1
  let tags : Fin (2^n) × Fin (8^n) := finProdFinEquiv.symm hx.1
  have h₁ := func_digits (d:=2) tags.1
  have h₂ := func_digits (d:=8) tags.2
  unfold fields flatten; dsimp only
  exact congrArg₂ Prod.mk (congrArg₂ Prod.mk (congrArg₂ Prod.mk h₁ h₂) rfl) rfl

theorem fields_time : ComputableInPolyTime fields enc fieldEnc := by
  have hn := ComputableInPolyTime.fst encUnary encNat
  have hi := ComputableInPolyTime.snd encUnary encNat
  have hd : ComputableInPolyTime (fun x : ℕ×ℕ => payload x.1) enc encNat := by
    unfold payload base; fun_prop
  have hs : ComputableInPolyTime (fun x : ℕ×ℕ => span x.1) enc encNat := by
    unfold span; fun_prop
  have h8 := ComputableInPolyTime.binary_pow' (.const 8) hn
  have hq := ComputableInPolyTime.binary_div.comp (hi.prod hs)
  have hh := ComputableInPolyTime.binary_div.comp (hq.prod hs)
  have hH := ComputableInPolyTime.binary_div.comp (hh.prod h8)
  have hC := ComputableInPolyTime.binary_mod.comp (hh.prod h8)
  have a := digits_time.comp (((ComputableInPolyTime.const 2).prod hH).prod hn)
  have c := digits_time.comp (((ComputableInPolyTime.const 8).prod hC).prod hn)
  have box {f : ℕ×ℕ → ℕ} (h : ComputableInPolyTime f enc encNat) :=
    (ComputableInPolyTime.binary_div.comp (h.prod hd)).prod (ComputableInPolyTime.binary_mod.comp (h.prod hd))
  exact ((a.prod c).prod (box (ComputableInPolyTime.binary_mod.comp (hq.prod hs)))).prod
    (box (ComputableInPolyTime.binary_mod.comp (hi.prod hs)))

def bitBound (n : ℕ) := 4*n+2*((n+3).size+1+((n+3).size+5)*(2*n))

theorem steps_bound (n : ℕ) : steps n≤2^(bitBound n) := by
  let d := (n+3).size
  have h := (Nat.lt_size_self (n+3)).le
  change n+3≤2^d at h
  have hb : base n≤2^(d+5) := by unfold base; rw [pow_add]; change (n+2)*32≤2^d*32; gcongr; omega
  have hp : payload n≤2^((d+5)*(2*n)) := by rw [pow_mul]; exact Nat.pow_le_pow_left hb _
  have hl : 2*n+1≤2^(d+1) := by rw [pow_succ]; omega
  have hs : span n≤2^(d+1+(d+5)*(2*n)) := by rw [pow_add]; exact Nat.mul_le_mul hl hp
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hs).trans_eq
  unfold bitBound; change 2^n*8^n*_ * _=_
  rw [show (8:ℕ)=2^3 by decide,←pow_mul,←pow_add,←pow_add,←pow_add]
  congr 1; dsimp [d]; ring

end Color.PostfixCounter
