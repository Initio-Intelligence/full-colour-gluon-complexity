import GluonHardness.FlatReadoutAddress
namespace Color.FlatReadoutCost
open FourGluonSeed SeparableTreeVertices RankArrayProgram PhysicalRankKernelCost FlatReadoutAddress
open Turing.MultiTapeTM BalancedInclusiveReadout BoundedPhysicalScalars InclusiveArrayAmplitude
open FlatRegisterCosts PhysicalRadixAddress PhysicalCellBitCost
variable {b B n : ℕ}

abbrev QuadInt := (ℤ×ℤ)×(ℤ×ℤ)
abbrev fourEnc := encPair (encPair encIntBin encIntBin) (encPair encIntBin encIntBin)
abbrev Values := (ℕ×ℕ)×(QuadInt×QuadInt)
abbrev valueEnc := encPair (encPair encUnary encUnary) (encPair fourEnc fourEnc)

def raw4 (f : Fin 4 → Word b B) : QuadInt := ((f 0 |>.raw,f 1 |>.raw),(f 2 |>.raw,f 3 |>.raw))
def leafValue (x : Values) :=
  let b := x.1.1
  let B := x.1.2
  let e := x.2.1
  let j := x.2.2
  let prod := fun a c : ℤ => (clip b B (a*c/2^b)).raw
  let sub := fun a c : ℤ => (clip b B (a-c)).raw
  let z := sub (sub (sub (prod e.1.1 j.1.1) (prod e.1.2 j.1.2)) (prod e.2.1 j.2.1)) (prod e.2.2 j.2.2)
  prod z z

theorem leaf_time : ComputableInPolyTime leafValue valueEnc encIntBin := by
  unfold leafValue; dsimp only; fun_prop

theorem leaf_exact (e j : Fin 4 → Word b B) :
    leafValue ((b,B),(raw4 e,raw4 j))=(square (contraction e j)).raw := rfl

theorem value_size (e j : Fin 4 → Word b B) :
    (valueEnc ((b,B),(raw4 e,raw4 j))).length≤40*(b+B+3) := by
  have h (f : Fin 4 → Word b B) : (fourEnc (raw4 f)).length≤9*(b+B+2)+4 := by
    simp only [fourEnc,raw4,length_encPair]; linarith [word_bits (f 0),word_bits (f 1),word_bits (f 2),word_bits (f 3)]
  have he := h e; have hj := h j
  simp only [valueEnc,length_encPair,encUnary_apply,List.length_replicate]
  simp only [fourEnc,raw4,length_encPair] at he hj ⊢; omega

/-- Meter the same balanced summation tree as the inclusive register readout.
Every internal addition is charged, including the last addition to zero. -/
def sumTree (addCost : Word b B → Word b B → ℕ) : List (Word b B × ℕ) → Word b B × ℕ
  | [] => (0,0)
  | (x,t)::rest =>
    let y := sumTree addCost rest
    (x+y.1,t+y.2+addCost x y.1)

def branches (addCost : Word b B → Word b B → ℕ) : (n : ℕ) →
    ((Fin n → Fin 16) → Word b B × ℕ) → Word b B × ℕ
  | 0,F => F Fin.elim0
  | n+1,F => sumTree addCost (List.ofFn (fun i => branches addCost n (fun x => F (Fin.cons i x))))

theorem sum_value (a : Word b B → Word b B → ℕ) (l : List (Word b B × ℕ)) : (sumTree a l).1=fold (l.map Prod.fst) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [sumTree, List.map_cons,fold,ih]

theorem branch_value (a : Word b B → Word b B → ℕ) (n : ℕ) (F : (Fin n → Fin 16) → Word b B × ℕ) :
    (branches a n F).1=states 16 n (fun x => (F x).1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [branches,sum_value,List.map_ofFn,Function.comp_def,ih,states]

private theorem sum_cost (a : Word b B → Word b B → ℕ) (l : List (Word b B × ℕ))
    (H K : ℕ) (ha : ∀ x y,a x y≤H) (hl : ∀ x∈l,x.2≤K) : (sumTree a l).2≤l.length*(K+H) := by
  induction l with
  | nil => simp [sumTree]
  | cons x l ih =>
    have ht := ih (fun y hy => hl y (by simp [hy]))
    have hx := hl x (by simp)
    have hh := ha x.1 (sumTree a l).1
    simp only [sumTree,List.length_cons,Nat.succ_mul l.length]; omega

theorem branch_cost (a : Word b B → Word b B → ℕ) (H K : ℕ) (ha : ∀ x y,a x y≤H) (n : ℕ)
    (F : (Fin n → Fin 16) → Word b B × ℕ) (hf : ∀ x,(F x).2≤K) :
    (branches a n F).2≤16^n*(K+n*H) := by
  induction n with
  | zero => simpa [branches] using hf Fin.elim0
  | succ n ih =>
    rw [branches]
    have hh := sum_cost a _ H (16^n*(K+n*H)) ha
      (fun x hx => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx; exact ih _ (fun y => hf (Fin.cons i y)))
    rw [List.length_ofFn] at hh
    apply hh.trans
    rw [pow_succ,Nat.succ_mul n]; have hp : 1≤16^n := Nat.one_le_pow _ _ (by decide)
    nlinarith [Nat.mul_le_mul_right H hp]

def values (r : Fin n) (bank : Registers n b B) (wave : (Fin n → Fin 16) → Fin 4 → Word b B)
    (c : Fin n → Fin 16) : Values :=
  ((b,B),(raw4 (wave c),raw4 (fun μ => (get bank ((state (c r)).2,μ)).get (index n (rootWord r c)))))

def eval (tAddr tLeaf : ℕ → ℕ) (plus : Word b B → Word b B → ℕ) (r : Fin n) (bank : Registers n b B)
    (wave : (Fin n → Fin 16) → Fin 4 → Word b B) :=
  branches plus n fun c =>
    let args := values r bank wave c
    let e := wave c
    let j := fun μ => (get bank ((state (c r)).2,μ)).get (index n (rootWord r c))
    (square (contraction e j),
      tAddr (FlatReadoutAddress.enc (digits c,r.val)).length+tLeaf (valueEnc args).length+8*transfer n b B)

theorem eval_exact (tA tL : ℕ → ℕ) (plus : Word b B → Word b B → ℕ) (r : Fin n) (bank : Registers n b B)
    (wave : (Fin n → Fin 16) → Fin 4 → Word b B) :
    (eval tA tL plus r bank wave).1=states 16 n (fun c => square (contraction (wave c)
      (fun μ => (get bank ((state (c r)).2,μ)).get (index n (rootWord r c))))) := branch_value ..

theorem readout_time :
    ∃ (tA sA tL sL : ℕ → ℕ) (C d E e : ℕ),
      ComputableInTimeAndSpaceOfLength plan FlatReadoutAddress.enc planEnc tA sA ∧
      ComputableInTimeAndSpaceOfLength leafValue valueEnc encIntBin tL sL ∧
      ∀ n b B (plus : Word b B → Word b B → ℕ) H, (∀ x y,plus x y≤H) →
        ∀ (r : Fin n) (bank : Registers n b B) (wave : (Fin n → Fin 16) → Fin 4 → Word b B),
          (eval tA tL plus r bank wave).2≤16^n*(C*(20*(n+1)+1)^d+E*(40*(b+B+3)+1)^e+8*transfer n b B+n*H) := by
  obtain ⟨tA,sA,hA,_,ma⟩ := plan_time
  obtain ⟨tL,sL,hL,_,ml⟩ := leaf_time
  obtain ⟨C,d,hC⟩ := Cslib.polynomiallyBounded_iff_le.mp hA
  obtain ⟨E,e,hE⟩ := Cslib.polynomiallyBounded_iff_le.mp hL
  refine ⟨tA,sA,tL,sL,C,d,E,e,ma,ml,?_⟩
  intro n b B plus H h r bank wave
  apply branch_cost _ _ _ h; intro c
  apply Nat.add_le_add_right; apply Nat.add_le_add
  · exact (hC _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (pointer_size r c)) _))
  · exact (hE _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (value_size _ _)) _))

end Color.FlatReadoutCost
