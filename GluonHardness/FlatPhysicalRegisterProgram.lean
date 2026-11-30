import GluonHardness.FlatPhysicalConvolution

namespace Color.FlatPhysicalRegisterProgram
open PhysicalRadixAddress FlatPhysicalConvolution RankTableStack
open ColoredArrayConvolution ColoredTransformTable ColoredRankedConvolution
open SeparableTreeVertices RankArrayProgram BalancedInclusiveReadout InclusiveArrayAmplitude
open BoundedRegisterEvaluator PreparedPhysicalEvaluator BinaryScatteringPreparation PhysicalCircuitHistory
set_option maxHeartbeats 1300000
variable {S : Type} [Zero S] [Add S] [Sub S] [Mul S] {n : ℕ}
@[local simp] private theorem get_val {A : Type} {m} (v : Vector A m) (i : Fin m) : v.get i=v[i.val] := rfl

def binary (op : Op) (a b : Block n S) : Block n S :=
  match op with
  | .add => Vector.ofFn fun i => a.get i + b.get i
  | .mul => Vector.ofFn fun i => a.get i * b.get i
  | .conv => FlatPhysicalConvolution.convolve a b
  | .select k => Vector.ofFn fun i => if rank n i.val=k then a.get i else b.get i

theorem packed_binary (op : Op) (a b : Table S 16 n) :
    binary op (pack a) (pack b)=pack (applyTable op a b) := by
  cases op with
  | conv => simpa [binary,applyTable,ColoredRegisterSchedule.correct] using convolve_eq a b
  | add | mul | select =>
    apply Vector.ext; intro i hi
    have h := rank_index ((index n).symm ⟨i,hi⟩)
    simp only [Equiv.apply_symm_apply] at h
    simp [pack,binary,applyTable,read_zip,h]

def step (env : Input → Block n S) : Cmd → List (Block n S) → List (Block n S)
  | .push i, s => env i::s
  | .apply op, y::x::s => binary op x y::s
  | .apply _,s => s

def stack (env : Input → Block n S) (l : List Cmd) (s : List (Block n S)) :=
  l.foldl (fun a i => step env i a) s

theorem stack_eq (env : Input → Table S 16 n) (l : List Cmd) (s : List (Table S 16 n)) :
    stack (fun i => pack (env i)) l (s.map pack)=(RankTableStack.run env l s).map pack := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    change stack _ l (step _ a (s.map pack))=_
    have he : step (fun i => pack (env i)) a (s.map pack)=(RankTableStack.step env a s).map pack := by
      cases a with
      | push => rfl
      | apply op =>
        cases s with
        | nil => rfl
        | cons x xs => cases xs <;> simp [step,RankTableStack.step,packed_binary]
    rw [he,ih]; rfl

def env (d : Data S 16 n) (v : Bank (Block n S)) : Input → Block n S
  | .current i => get v i
  | i => pack (load d d.singleton i)

def stages (d : Data S 16 n) (v : Bank (Block n S)) (terms : Component → Term) :=
  make fun o => (stack (env d v) (compile (terms o)) []).headD (env d v .zero)

def packBank (a : Bank (Table S 16 n)) := make fun i => pack (get a i)

theorem compile_stage (d : Data S 16 n) (v : Bank (Table S 16 n)) (terms : Component → Term) :
    stages d (packBank v) terms=packBank (pass d v terms) := by
  have he : env d (packBank v)=fun i => pack (load d v i) := by
    funext i; cases i <;> simp [env,load,packBank]
  apply bank_ext; intro o
  simp only [stages,get_make,he]
  simp only [packBank,get_make,pass_read]
  rw [←show ([] : List (Table S 16 n)).map pack=[] from rfl,stack_eq,compile_correct]
  rfl

def loop (d : Data S 16 n) : ℕ → Bank (Block n S)
  | 0 => packBank d.singleton
  | t+1 => stages d (loop d t) (fun o => updateTerm o (t+2))

theorem loop_eq (d : Data S 16 n) (t : ℕ) : loop d t=packBank (rankLoop d t) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [loop,rankLoop,ih,compile_stage]

def execute (d : Data S 16 n) (wave : (Fin n → Fin 16) → Fin 4 → S) (r : Fin n) : S :=
  let bank := stages d (loop d (n-3)) numeratorTerm
  states 16 n fun c => square (contraction (wave c)
    (fun i => (get bank ((state (c r)).2,i)).get (index n (rootWord r c))))

theorem execute_eq (d : Data S 16 n) (wave : (Fin n → Fin 16) → Fin 4 → S) (r : Fin n) :
    execute d wave r=RoundedPhysicalEvaluator.scalarRun d wave r (fun c => (state c).2) := by
  have hr : pass d (rankLoop d (n-3)) numeratorTerm=(amputate d (n-3)).result := root_bank d _
  simp only [execute,loop_eq,compile_stage,hr]
  simp only [packBank,get_make,pack,get_val,
    Vector.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply,RoundedPhysicalEvaluator.scalarRun]

def evaluate (n L k : ℕ) (p : Momenta) (r : Fin n) :=
  let b := RoundedPhysicalEvaluator.precision n L k
  let B := outputBits n L
  execute (inputs B (prepared b n p)) (fun c i => clamp B (external b p r c i)) r

theorem absolute_error {n L k : ℕ} (p : Fin n → RationalMomentumHeight.Q4) (hp : ∀ i,RationalMomentumHeight.Height L (p i))
    (hnul : ∀ i,RationalMomentumHeight.dot (p i) (p i)=0) (hnz : ∀ i,p i≠0) (root : Fin n) (hn : 3≤n) :
    |DyadicCircuitEvaluation.decode (RoundedPhysicalEvaluator.precision n L k) (evaluate n L k (encoded p) root).raw -
      TreeInclusiveObservable.squaredNorm (fun i => RationalPolarizationFrame.liftQ (p i)) (pols p) root|≤1/2^k := by
  simpa only [BoundedRegisterEvaluator.evaluate,evaluate,execute_eq,run_eq] using BoundedRegisterEvaluator.accuracy (k:=k) p hp hnul hnz root hn

end Color.FlatPhysicalRegisterProgram
