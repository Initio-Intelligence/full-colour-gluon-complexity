import GluonHardness.FlatReadoutCost

namespace Color.FlatDigitReadout
open FourGluonSeed SeparableTreeVertices RankArrayProgram PhysicalRankKernelCost FlatReadoutAddress
open Turing.MultiTapeTM BalancedInclusiveReadout BoundedPhysicalScalars InclusiveArrayAmplitude
open PhysicalRadixAddress PhysicalCellBitCost FlatReadoutCost
variable {b B n : ℕ}

abbrev PlusArgs := (ℕ×ℕ)×(ℤ×ℤ)
abbrev plusEnc := encPair (encPair encUnary encUnary) (encPair encIntBin encIntBin)
def plusCell (x : PlusArgs) := (clip x.1.1 x.1.2 (x.2.1+x.2.2)).raw
theorem plus_time : ComputableInPolyTime plusCell plusEnc encIntBin := by unfold plusCell; fun_prop
theorem plus_correct (u v : Word b B) : plusCell ((b,B),u.raw,v.raw)=(u+v).raw := rfl

def plusCost (t : ℕ → ℕ) (n : ℕ) (u v : Word b B) :=
  t (plusEnc ((b,B),u.raw,v.raw)).length + 4*PhysicalCellBitCost.transfer n b B+20*(n+1)
theorem plus_size (u v : Word b B) : (plusEnc ((b,B),u.raw,v.raw)).length≤10*(b+B+2) := by
  have hu := word_bits u; have hv := word_bits v
  simp only [plusEnc,length_encPair,encUnary_apply,List.length_replicate]; omega

/-- Enumerate the sixteen children at each leg in the order used by the
physical readout. Only the digit acc and the current child sums are needed. -/
def scan (add : Word b B → Word b B → ℕ) (f : List ℕ → Word b B × ℕ) :
    ℕ → List ℕ → Word b B × ℕ
  | 0,acc => f acc.reverse
  | k+1,acc => sumTree add (List.ofFn (fun i : Fin 16 => scan add f k (i.val::acc)))

theorem scan_branches (a : Word b B → Word b B → ℕ) (f : List ℕ → Word b B×ℕ)
    (k : ℕ) (acc : List ℕ) :
    scan a f k acc=branches a k (fun c => f (acc.reverse++digits c)) := by
  induction k generalizing acc with
  | zero => simp [scan,branches,digits]
  | succ k ih =>
    unfold scan branches
    congr 1; congr 1; funext i
    rw [ih]; congr 1; funext c
    simp [digits,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]

abbrev Waves (b B : ℕ) := Fin 2 → Fin 4 → Word b B
def leaf (tA tL : ℕ → ℕ) (r : Fin n) (bank : Registers n b B) (waves : Waves b B) (ds : List ℕ) :=
  let ptr := plan (ds,r.val)
  if h : ptr.1<17^n ∧ ptr.2.1<2 ∧ ptr.2.2<8 then
    let e := waves ⟨ptr.2.1,h.2.1⟩
    let j := fun μ => (get bank (⟨ptr.2.2,h.2.2⟩,μ)).get ⟨ptr.1,h.1⟩
    (square (contraction e j),tA (FlatReadoutAddress.enc (ds,r.val)).length+
      tL (valueEnc ((b,B),(raw4 e,raw4 j))).length+8*transfer n b B+20*(n+1))
  else (0,0)

theorem leaf_digits (tA tL : ℕ → ℕ) (r : Fin n) (bank : Registers n b B) (waves : Waves b B)
    (c : Fin n → Fin 16) :
    let e := waves (state (c r)).1
    let j := fun μ => (get bank ((state (c r)).2,μ)).get (index n (rootWord r c))
    leaf tA tL r bank waves (digits c)=(square (contraction e j),
      tA (FlatReadoutAddress.enc (digits c,r.val)).length+
      tL (valueEnc ((b,B),(raw4 e,raw4 j))).length+8*transfer n b B+20*(n+1)) := by
  simp only [leaf,plan_correct,Fin.is_lt,and_self,dite_true,Fin.eta]

def run (tA tL tP : ℕ → ℕ) (r : Fin n) (bank : Registers n b B) (waves : Waves b B) :=
  scan (plusCost tP n) (leaf tA tL r bank waves) n []

theorem run_value (tA tL tP : ℕ → ℕ) (r : Fin n) (bank : Registers n b B) (waves : Waves b B) :
    (run tA tL tP r bank waves).1=states 16 n (fun c => square (contraction (waves (state (c r)).1)
      (fun μ => (get bank ((state (c r)).2,μ)).get (index n (rootWord r c))))) := by
  simp only [run,scan_branches,List.reverse_nil,List.nil_append,branch_value,leaf_digits]

def bound (t : ℕ → ℕ) (n b B : ℕ) :=
  t (20*(n+1)) + t (40*(b+B+3)) + 8*transfer n b B+20*(n+1)+
    n*(t (10*(b+B+2))+4*transfer n b B+20*(n+1))

theorem run_time {T tA tL tP : ℕ → ℕ} (ha : ∀ i,tA i≤T i) (hl : ∀ i,tL i≤T i)
    (hp : ∀ i,tP i≤T i) (hm : Monotone T) (r : Fin n) (bank : Registers n b B) (waves : Waves b B) :
    (run tA tL tP r bank waves).2≤16^n*bound T n b B := by
  simp only [run,scan_branches,List.reverse_nil,List.nil_append]
  apply branch_cost
  · intro u v
    unfold plusCost
    gcongr; exact (hp _).trans (hm (plus_size u v))
  · intro c
    rw [leaf_digits]
    dsimp only; gcongr
    · exact (ha _).trans (hm (pointer_size r c))
    · exact (hl _).trans (hm (value_size _ _))

end Color.FlatDigitReadout
