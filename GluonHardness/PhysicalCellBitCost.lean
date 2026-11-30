import GluonHardness.PhysicalCellRuntime
import GluonHardness.BinaryPreparationCost

namespace Color.PhysicalCellBitCost
open Turing.MultiTapeTM PhysicalCellRuntime PhysicalRadixAddress BoundedPhysicalScalars FlatPhysicalConvolution
open ColoredTableMachine
set_option maxHeartbeats 1200000
abbrev ArithmeticArgs := ((ℕ×ℕ)×ℕ)×Values
abbrev argEnc := encPair (encPair (encPair encUnary encUnary) encUnary) valsEnc
def arith (t : ArithmeticArgs) := arithmetic t.1.1.1 t.1.1.2 t.1.2 t.2

theorem req_size {n} (op : Instruction n) (a : Fin (17^n)) :
    (reqEnc ((n,desc op),a.val)).length≤100*(n+1) := by
  have h := index_bits a
  have hs (s : Slot n) := (slotId s).isLt
  cases op with
  | zero | mask | productAdd | selectRank =>
    simp only [reqEnc,opEnc,length_encPair,encUnary_apply,List.length_replicate,desc,slotId] <;> omega
  | coordinate s i v => cases v <;> simp only [reqEnc,opEnc,length_encPair,encUnary_apply,List.length_replicate,desc,
      Bool.true_eq,↓reduceIte,Bool.false_eq_true] <;> have := hs s <;> omega

theorem tag_bound {n} (op : Instruction n) (a : ℕ) : (requests ((n,desc op),a)).1.1≤4 := by
  cases op with
  | coordinate s i inv => cases inv <;> by_cases h : atDigit a i.val=0 <;> simp [requests,desc,h]
  | mask s k => by_cases h : rank n a=k.val <;> simp [requests,desc,h]
  | zero | productAdd | selectRank => simp [requests,desc]

theorem peek_bits {n b B} (F : Blocks n (Word b B)) (p : Pointer) :
    (encIntBin (peek F p)).length≤b+B+2 := by
  unfold peek; split
  · exact word_bits _
  · simp [length_encIntBin]

def args {n b B} (F : Blocks n (Word b B)) (op : Instruction n) (a : Fin (17^n)) : ArithmeticArgs :=
  let r := requests ((n,desc op),a.val)
  (((b,B),r.1.1),((peek F r.1.2,peek F r.2.1),peek F r.2.2))

theorem arg_size {n b B} (F : Blocks n (Word b B)) (op : Instruction n) (a : Fin (17^n)) :
    (argEnc (args F op a)).length≤20*(b+B+2) := by
  let r := requests ((n,desc op),a.val)
  have h := tag_bound op a.val
  have h₁ := peek_bits F r.1.2
  have h₂ := peek_bits F r.2.1
  have h₃ := peek_bits F r.2.2
  dsimp only [r] at *
  simp only [args,argEnc,valsEnc,length_encPair,encUnary_apply,List.length_replicate]; omega

/-- Cost in the bit model with indexed reads. It charges both native Turing
subroutines and four transfers (three operands and one destination). Each
transfer includes a block index, a base-17 cell address and a signed word. -/
def transfer (n b B : ℕ) := 2*n+6+5*n+b+B+2
def cost (tr ta : ℕ → ℕ) {n b B} (F : Blocks n (Word b B)) (op : Instruction n) (a : Fin (17^n)) :=
  tr (reqEnc ((n,desc op),a.val)).length + ta (argEnc (args F op a)).length + 4*transfer n b B

def bound (C d E e n b B : ℕ) := C*(100*(n+1)+1)^d + E*(20*(b+B+2)+1)^e+4*transfer n b B

theorem machines :
    ∃ (tr sr ta sa : ℕ → ℕ) (C d E e : ℕ),
      Cslib.PolynomiallyBounded sr ∧ Cslib.PolynomiallyBounded sa ∧
      ComputableInTimeAndSpaceOfLength requests reqEnc readsEnc tr sr ∧
      ComputableInTimeAndSpaceOfLength arith argEnc encIntBin ta sa ∧
      ∀ {n b B} (F : Blocks n (Word b B)) (op : Instruction n) (a : Fin (17^n)),
        cost tr ta F op a ≤ bound C d E e n b B := by
  obtain ⟨tr,sr,hrt,hrs,hr⟩ := request_time
  obtain ⟨ta,sa,hat,has,ha⟩ := arithmetic_time
  obtain ⟨C,d,hc⟩ := Cslib.polynomiallyBounded_iff_le.mp hrt
  obtain ⟨E,e,he⟩ := Cslib.polynomiallyBounded_iff_le.mp hat
  refine ⟨tr,sr,ta,sa,C,d,E,e,hrs,has,hr,ha,?_⟩
  intro n b B F op a
  unfold cost bound
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · exact (hc _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := req_size op a; omega) _))
  · exact (he _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := arg_size F op a; omega) _))

end Color.PhysicalCellBitCost
