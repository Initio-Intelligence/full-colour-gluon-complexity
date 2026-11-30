import GluonHardness.BinaryScatteringRuntime
import GluonHardness.ColoredArrayConvolution

namespace Color.BinarySupportCache
open ColoredTransformTable ColoredArrayConvolution ColoredRankedConvolution
open BinaryScatteringPreparation
variable {A : Type} {q n : ℕ}

def binaryWord (x : Word q n) : Word 1 n :=
  fun i => if (x i).isSome then some 0 else none

def flags (x : Word q n) : Mask := List.ofFn fun i => (x i).isSome

theorem flags_eq (x : Word q n) : flags x=mask (support x) := by
  unfold flags mask; apply congrArg List.ofFn; funext i
  cases h : x i <;> simp [support,h]

theorem same_flags (x : Word q n) : flags (binaryWord x)=flags x := by
  unfold flags; apply congrArg List.ofFn; funext i
  cases h : x i <;> simp [binaryWord,h]

def cache (n : ℕ) (f : Mask → A) := tabulate 1 n (fun x => f (flags x))

def fromCache (a : Table A 1 n) := tabulate q n fun x => read n a (binaryWord x)

theorem lookup (f : Mask → A) (x : Word q n) :
    read n (fromCache (cache n f)) x = f (mask (support x)) := by
  simp only [fromCache,cache,read_tabulate]; rw [same_flags,flags_eq]

/-- Counts actual invocations of the mask-dependent builder in the binary table. -/
def counted {B : Type} (m : ℕ) (f : Word 1 m → B) : Table B 1 m × ℕ :=
  match m with
  | 0 => (f Fin.elim0,1)
  | k+1 =>
    let a := counted k (fun x => f (Fin.cons none x))
    let b := counted k (fun x => f (Fin.cons (some 0) x))
    ((a.1,Vector.replicate 1 b.1),a.2+b.2)

theorem counted_eq {B : Type} (m : ℕ) (f : Word 1 m → B) :
    counted m f=(tabulate 1 m f,2^m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [counted,ih,tabulate,pow_succ,Nat.mul_two]
    congr 2

def build (n : ℕ) (f : Mask → A) := counted n (fun x => f (flags x))

theorem build_spec (n : ℕ) (f : Mask → A) : build n f=(cache n f,2^n) :=
  counted_eq _ _

end Color.BinarySupportCache
