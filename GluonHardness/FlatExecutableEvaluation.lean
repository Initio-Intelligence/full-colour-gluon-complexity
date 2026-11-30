import GluonHardness.FlatPhysicalDriver

namespace Color.FlatExecutableEvaluation
open RankArrayProgram RankTableStack FlatPhysicalDriver PhysicalRankKernelCost
open FlatRegisterCosts FlatInputTables FlatPreparedCells FlatPhysicalRegisterProgram
open BinaryScatteringPreparation SeparableTreeVertices BoundedPhysicalScalars
variable {n b B : ℕ}
set_option maxHeartbeats 1400000
attribute [local irreducible] FlatInputTables.blocks RankTableStack.numeratorTerm

abbrev Memory (n b B : ℕ) := List (Key×BlockWord n b B)

def store (p : Momenta) (n b B : ℕ) : Memory n b B :=
  blocks.map fun i => (key i,block p n b B i)

def fetch (i : Input) : Memory n b B → BlockWord n b B
  | [] => Vector.replicate _ 0
  | (j,v)::rest => if key i=j then v else fetch i rest

theorem fetch_store (p : Momenta) (n b B : ℕ) (i : Input) :
    fetch i (store p n b B)=block p n b B i := by
  have aux (l : List Input) (hi : i∈l) :
      fetch i (l.map (fun j => (key j,block p n b B j)))=block p n b B i := by
    induction l with
    | nil => simp at hi
    | cons j xs ih =>
      simp only [List.map_cons,fetch]
      split
      next h => have he := congrArg input h; rw [input_key,input_key] at he; rw [he]
      next h =>
        exact ih ((List.mem_cons.mp hi).resolve_left (fun e => h (congrArg key e)))
  exact aux blocks (mem_blocks i)

def stage (q : Tables n b B) (v : Registers n b B) (f : Component → Term) :=
  let e := FlatPhysicalDriver.env q v
  make fun o => (stack e (compile (f o)) []).headD (e .zero)

def ranks (q : Tables n b B) : ℕ → Registers n b B
  | 0 => make fun o => q (.current o)
  | k+1 => stage q (ranks q k) (fun o => updateTerm o (k+2))

def bank (p : Momenta) (n b B : ℕ) :=
  let mem := store p n b B
  let q := fun i => fetch i mem
  stage q (ranks q (n-3)) numeratorTerm

theorem bank_eq (T : ℕ → ℕ) (p : Momenta) (n b B : ℕ) :
    bank p n b B=(core T (block p n b B)).1 := by
  have h (q : Tables n b B) (v : Registers n b B) (f : Component → Term) :
      (FlatPhysicalDriver.stage T q v f).1=stage q v f := by
    simp only [FlatPhysicalDriver.stage,stage,get_make,run_value]
  have ih (q : Tables n b B) (k : ℕ) : (FlatPhysicalDriver.ranks T q k).1=ranks q k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [FlatPhysicalDriver.ranks,ranks,h,ih]
  simp only [bank,fetch_store,core,h,ih]

def sumDigits (f : List ℕ → Word b B) : ℕ → List ℕ → Word b B
  | 0,ds => f ds.reverse
  | m+1,ds => BalancedInclusiveReadout.fold (List.ofFn (fun i : Fin 16 => sumDigits f m (i.val::ds)))

theorem sum_scan (f : List ℕ → Word b B×ℕ) (a : Word b B → Word b B → ℕ) (m : ℕ) (ds : List ℕ) :
    sumDigits (fun x => (f x).1) m ds=(FlatDigitReadout.scan a f m ds).1 := by
  induction m generalizing ds with
  | zero => rfl
  | succ m ih => simp only [sumDigits,FlatDigitReadout.scan,FlatReadoutCost.sum_value,List.map_ofFn,Function.comp_def,ih]

def single (r : Fin n) (v : Registers n b B) (waves : FlatDigitReadout.Waves b B) (ds : List ℕ) : Word b B :=
  let ptr := FlatReadoutAddress.plan (ds,r.val)
  if h : ptr.1<17^n ∧ ptr.2.1<2 ∧ ptr.2.2<8 then
    BalancedInclusiveReadout.square (BalancedInclusiveReadout.contraction (waves ⟨ptr.2.1,h.2.1⟩)
      (fun μ => (get v (⟨ptr.2.2,h.2.2⟩,μ)).get ⟨ptr.1,h.1⟩))
  else 0

theorem read_eq (T : ℕ → ℕ) (r : Fin n) (v : Registers n b B) (waves : FlatDigitReadout.Waves b B) :
    sumDigits (single r v waves) n []=(FlatDigitReadout.run T T T r v waves).1 := by
  have h (ds : List ℕ) : single r v waves ds=(FlatDigitReadout.leaf T T r v waves ds).1 := by
    unfold single FlatDigitReadout.leaf; dsimp only; split <;> rfl
  simp only [funext h,FlatDigitReadout.run,←sum_scan]

/-- Executable value path. The precision, register bank, state traversal and
encoded fraction depend only on the input and fixed rational coupling. -/
def evaluate (g : ℚ) (n L k : ℕ) (p : Momenta) (r : Fin n) :=
  let w := FlatResourceParameters.widths n L k
  let v := bank p n w.1 w.2
  let waves := Vector.ofFn (fun h => Vector.ofFn (wave p w.1 w.2 r h))
  let read := sumDigits (single r v (fun h i => (waves.get h).get i)) n []
  FlatRationalOutput.output g ((n,w.1),read.raw)

theorem evaluate_eq (g : ℚ) (T : ℕ → ℕ) (n L k : ℕ) (p : Momenta) (r : Fin n) :
    evaluate g n L k p r=(driver g T n L k p r).1 := by
  have getWave (b B : ℕ) (h : Fin 2) (i : Fin 4) :
      (((Vector.ofFn (fun h => Vector.ofFn (wave p b B r h))).get h).get i)=wave p b B r h i := by
    simp [Vector.get]; rfl
  simp only [evaluate,driver,getWave,bank_eq T,read_eq T]

end Color.FlatExecutableEvaluation
