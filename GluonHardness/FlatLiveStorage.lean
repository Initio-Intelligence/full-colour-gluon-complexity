import GluonHardness.FlatMachineWorkspace

noncomputable section
namespace Color.FlatLiveStorage
open Turing.MultiTapeTM FlatNativeRoutines FlatMachineWorkspace FlatPreparedCells FlatInputTables
open RankTableStack RankArrayProgram PhysicalRankKernelCost FlatPhysicalRegisterProgram
open FlatRegisterCosts FlatControllerBudget FlatResourceParameters BoundedPhysicalScalars
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
attribute [local irreducible] FlatInputTables.blocks RankTableStack.sizeLimit

/-- During a 16-way sum each suspended frame retains its digit prefix and
at most sixteen returned mantissas, plus one running sum and the loop index. -/
def frame (b B : ℕ) (ds : List ℕ) :=
  ((encList encNat) ds).length+17*(b+B+2)+ds.length+32

def walkSpace (b B : ℕ) : ℕ → List ℕ → ℕ
  | 0,ds => frame b B ds
  | k+1,ds => frame b B ds+Finset.univ.sup (fun i : Fin 16 => walkSpace b B k (i.val::ds))

def frameLimit (n b B : ℕ) := 10*n+17*(b+B+2)+32

theorem walk_space {n : ℕ} (b B k : ℕ) (ds : List ℕ)
    (hn : ds.length+k=n) (hv : ∀ z∈ds,z<16) : walkSpace b B k ds≤(k+1)*frameLimit n b B := by
  have hf : frame b B ds≤frameLimit n b B := by
    have sz := length_encList_le encNat ds (b:=4) (fun z hz => by
      simpa [encNat_apply,←Nat.size_eq_bits_len] using Nat.size_le.mpr (hv z hz))
    unfold frame frameLimit; omega
  induction k generalizing ds with
  | zero => simpa only [walkSpace,zero_add,one_mul] using hf
  | succ k ih =>
    have hc : Finset.univ.sup (fun i : Fin 16 => walkSpace b B k (i.val::ds))≤(k+1)*frameLimit n b B := by
      apply Finset.sup_le; intro i _
      have hu : ∀ z∈i.val::ds,z<16 := by intro z hz; rcases List.mem_cons.mp hz with rfl|hm; exact i.isLt; exact hv z hm
      have hl : (i.val::ds).length+k=n := by simp only [List.length_cons]; omega
      exact ih _ hl hu (by
        have sz := length_encList_le encNat (i.val::ds) (b:=4) (fun z hz => by
          simpa [encNat_apply,←Nat.size_eq_bits_len] using Nat.size_le.mpr (hu z hz))
        unfold frame frameLimit; simp only [List.length_cons] at *; omega)
    rw [walkSpace,Nat.succ_mul (k+1)]
    exact (Nat.add_le_add hf hc).trans_eq (Nat.add_comm ..)

theorem stack_slots {n b B} (env : Input → BlockWord n b B) (before : List Cmd) (s : List (BlockWord n b B)) :
    (FlatPhysicalRegisterProgram.stack env before s).length≤s.length+before.length := by
  induction before generalizing s with
  | nil => simp [FlatPhysicalRegisterProgram.stack]
  | cons c cs ih =>
    change (FlatPhysicalRegisterProgram.stack env cs (FlatPhysicalRegisterProgram.step env c s)).length≤_
    have h : (FlatPhysicalRegisterProgram.step env c s).length≤s.length+1 := by
      cases c with
      | push i => simp [FlatPhysicalRegisterProgram.step]
      | apply op => cases s with
        | nil => simp [FlatPhysicalRegisterProgram.step]
        | cons x xs => cases xs <;> simp [FlatPhysicalRegisterProgram.step]
    have H := ih (FlatPhysicalRegisterProgram.step env c s)
    simp only [List.length_cons]; omega

theorem prefix_slots {n b B} (env : Input → BlockWord n b B) {term : Term} (h : (compile term).length≤stageLimit)
    (l r : List Cmd) (he : compile term=l++r) : (FlatPhysicalRegisterProgram.stack env l []).length≤stageLimit := by
  have hh := stack_slots env l []
  rw [he,List.length_append] at h
  simp only [List.length_nil,zero_add] at hh; omega

/-- A table cell can be retained together with its block, stack and word
address. This also bounds the cost of retaining indexed operand records. -/
def stride (n b B : ℕ) := 10*(n+1)+b+B+Nat.card Key+stageLimit+blocks.length+128

def slots (n z : ℕ) := (blocks.length+3*32+z+1)*17^n+ColoredTableMachine.capacity 16 n+8

def fixed (T : ℕ → ℕ) (n L k b B : ℕ) :=
  let A := argumentLimit n L k b B
  4*(T A+A+1)+passSize n+T (selectSize n)+(n+1)*frameLimit n b B

/-- The shared arena includes the input, the emitted fraction, native
work tapes, both opcode streams, and the readout traversal. -/
def arena (T : ℕ → ℕ) (n L k b B : ℕ) :=
  slots n stageLimit*stride n b B+fixed T n L k b B

theorem live_prefix {n b B} (T : ℕ → ℕ) (L k : ℕ) (env : Input → BlockWord n b B)
    {term : Term} (ht : (compile term).length≤stageLimit) (l r : List Cmd) (he : compile term=l++r) :
    slots n (FlatPhysicalRegisterProgram.stack env l []).length*stride n b B+fixed T n L k b B≤arena T n L k b B := by
  have hw := prefix_slots env ht l r he
  unfold arena slots; gcongr

def coefficient (T : ℕ → ℕ) (n L k b B : ℕ) :=
  (blocks.length+3*32+stageLimit+1+2*(n+1)+5+10)*stride n b B+fixed T n L k b B

theorem arena_bound (T : ℕ → ℕ) (n L k b B : ℕ) :
    arena T n L k b B≤17^n*coefficient T n L k b B := by
  have scale (a c x f p : ℕ) (hp : 1≤p) :
      ((a*p+(c*p+2))+8)*x+f ≤ p*((a+c+10)*x+f) := by
    have H : 10≤10*p := by simpa using Nat.mul_le_mul_left 10 hp
    have hf : f≤p*f := Nat.le_mul_of_pos_left _ hp
    calc
      _ ≤ ((a+c+10)*p)*x+p*f := by
        apply Nat.add_le_add _ hf
        apply Nat.mul_le_mul_right
        rw [Nat.add_mul,Nat.add_mul]; omega
      _ = _ := by ring
  have H := scale (blocks.length+3*32+stageLimit+1) (2*(n+1)+5) (stride n b B)
    (fixed T n L k b B) (17^n) (Nat.one_le_pow n 17 (by decide))
  simpa only [arena,slots,ColoredTableMachine.capacity,coefficient,Nat.add_assoc] using H

def storage (T : ℕ → ℕ) (s : ℕ) := 17*coefficient T s s s (wordBound s) (wordBound s)

theorem storage_poly (T : ℕ → ℕ) (hT : Cslib.PolynomiallyBounded T) :
    Cslib.PolynomiallyBounded (storage T) := by
  have hw := wordBound_poly
  unfold storage coefficient stride fixed argumentLimit selectSize size passSize frameLimit
  generalize blocks.length = C; generalize stageLimit = Z; generalize Nat.card Key = K
  generalize Nat.card SeparableTreeVertices.Component = N
  dsimp only
  fun_prop

theorem total_space (T : ℕ → ℕ) (hT : Monotone T) {n L k : ℕ} (hn : 1≤n) :
    let w := widths n L k
    arena T n L k w.1 w.2≤17^(n-1)*storage T (n+L+k) := by
  let s := n+L+k
  have hN : n≤s := by dsimp [s]; omega
  have hL : L≤s := by dsimp [s]; omega
  have hK : k≤s := by dsimp [s]; omega
  have ⟨hb,hB⟩ := widths_mono hN hL hK
  have h₁ : (widths n L k).1≤wordBound s := hb.trans (by unfold wordBound; omega)
  have h₂ : (widths n L k).2≤wordBound s := hB.trans (by unfold wordBound; omega)
  have H : coefficient T n L k (widths n L k).1 (widths n L k).2≤
      coefficient T s s s (wordBound s) (wordBound s) := by
    unfold coefficient stride fixed argumentLimit selectSize size passSize frameLimit
    dsimp only
    generalize blocks.length = C; generalize stageLimit = Z; generalize Nat.card Key = K
    generalize Nat.card SeparableTreeVertices.Component = N
    gcongr <;> apply hT <;> gcongr
  exact ((arena_bound T n L k _ _).trans (Nat.mul_le_mul_left _ H)).trans_eq (by rw [base hn,Nat.mul_assoc]; rfl)

end Color.FlatLiveStorage
