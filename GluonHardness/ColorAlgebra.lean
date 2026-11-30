import Std

/-!
Exact finite arithmetic for the SU(3) color gadget.

An element `(a,b)` represents `a + b sqrt(3)`. This file uses integer pairs,
not floating-point arithmetic. Multiplication is reduced modulo `t² = 3`.
The zero branch only avoids evaluating an unused second operand.
-/
namespace Color

abbrev ZRoot3 := Int × Int

namespace ZRoot3

def zero : ZRoot3 := (0, 0)
def one : ZRoot3 := (1, 0)
def add (x y : ZRoot3) : ZRoot3 := (x.1 + y.1, x.2 + y.2)
def neg (x : ZRoot3) : ZRoot3 := (-x.1, -x.2)
def scale (n : Int) (x : ZRoot3) : ZRoot3 := (n*x.1, n*x.2)
def mul (x y : ZRoot3) : ZRoot3 :=
  if x = zero then zero else
  (x.1*y.1 + 3*x.2*y.2, x.1*y.2 + x.2*y.1)

theorem mul_formula (x y : ZRoot3) :
    mul x y = (x.1*y.1 + 3*x.2*y.2, x.1*y.2 + x.2*y.1) := by
  unfold mul
  split
  · rename_i h
    subst x
    simp [zero]
  · rfl

theorem add_assoc (x y z : ZRoot3) : add (add x y) z = add x (add y z) := by
  simp [add, Int.add_assoc]

theorem add_comm (x y : ZRoot3) : add x y = add y x := by
  simp [add, Int.add_comm]

theorem add_zero (x : ZRoot3) : add x zero = x := by
  cases x
  simp [add, zero]

theorem add_neg (x : ZRoot3) : add x (neg x) = zero := by
  simp only [add, neg, zero, Prod.mk.injEq]
  constructor <;> omega

theorem mul_comm (x y : ZRoot3) : mul x y = mul y x := by
  simp only [mul_formula]
  simp [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, Int.add_comm]

theorem mul_assoc (x y z : ZRoot3) : mul (mul x y) z = mul x (mul y z) := by
  simp only [mul_formula, Int.mul_add, Int.add_mul]
  simp [Int.add_assoc, Int.add_left_comm, Int.add_comm,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem mul_one (x : ZRoot3) : mul x one = x := by
  cases x
  simp [mul_formula, one]

theorem mul_add (x y z : ZRoot3) : mul x (add y z) = add (mul x y) (mul x z) := by
  simp only [mul_formula, add, Int.mul_add, Int.add_mul]
  simp [Int.add_assoc, Int.add_left_comm, Int.add_comm,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem sqrt3_squared : mul (0, 1) (0, 1) = (3, 0) := by decide

end ZRoot3

abbrev ColorIndex := Fin 8
theorem colorIndex_cases : ∀ a : ColorIndex,
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide

abbrev Tensor4 := ColorIndex → ColorIndex → ColorIndex → ColorIndex → ZRoot3

def sum8 (f : ColorIndex → ZRoot3) : ZRoot3 :=
  ZRoot3.add (f 0) (ZRoot3.add (f 1) (ZRoot3.add (f 2)
  (ZRoot3.add (f 3) (ZRoot3.add (f 4) (ZRoot3.add (f 5)
  (ZRoot3.add (f 6) (f 7)))))))

def compose (A B : Tensor4) : Tensor4 := fun a b c d =>
  sum8 fun e => sum8 fun f => ZRoot3.mul (A a b e f) (B e f c d)

def tensorScale (n : Int) (A : Tensor4) : Tensor4 :=
  fun a b c d => ZRoot3.scale n (A a b c d)

def tensorAdd (A B : Tensor4) : Tensor4 :=
  fun a b c d => ZRoot3.add (A a b c d) (B a b c d)

def identity : Tensor4 := fun a b c d =>
  if a = c ∧ b = d then (1, 0) else (0, 0)

def swap : Tensor4 := fun a b c d =>
  if a = d ∧ b = c then (1, 0) else (0, 0)

def cupCap : Tensor4 := fun a b c d =>
  if a = b ∧ c = d then (1, 0) else (0, 0)

def tensorTrace (A : Tensor4) : ZRoot3 := sum8 fun a => sum8 fun b => A a b a b

end Color
