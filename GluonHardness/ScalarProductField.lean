import GluonHardness.BinaryVertexWeights

namespace Color.ScalarProductField
open Turing.MultiTapeTM SourceCountingReduction RationalInterpolationRuntime BinaryQuadraticRounding
open BinaryVertexWeights

/-- A single denominator is shared by the rational and square-root numerators.
Multiplication therefore adds the operand heights up to a two-bit constant. -/
abbrev Triple := (ℤ×ℤ)×ℤ
abbrev encoding := encPair (encPair encIntBin encIntBin) encIntBin

def toPair (x : Triple) : Pair := ((x.1.1,x.2),(x.1.2,x.2))
def fromPair (y : Pair) : Triple := ((y.1.1*y.2.2,y.2.1*y.1.2),y.1.2*y.2.2)
def embed (r : Fraction) : Triple := ((r.1,0),r.2)
def mul (u v : Triple) : Triple :=
  ((u.1.1*v.1.1+3*u.1.2*v.1.2,u.1.1*v.1.2+u.1.2*v.1.1),u.2*v.2)
def Represents (x : Triple) (v : ℝ) := BinaryVertexWeights.Represents (toPair x) v

theorem spec (x : Triple) (v : ℝ) : Represents x v ↔ x.2≠0 ∧
    ((x.1.1:ℝ)+(x.1.2:ℝ)*Real.sqrt 3)/(x.2:ℝ)=v := by
  simp only [Represents,BinaryVertexWeights.Represents,toPair,value,Rat.cast_div,Rat.cast_intCast]
  constructor
  · rintro ⟨h,_,rfl⟩; exact ⟨h,by ring⟩
  · rintro ⟨h,rfl⟩; exact ⟨h,h,by ring⟩

theorem from_rep {y v} (hy : BinaryVertexWeights.Represents y v) : Represents (fromPair y) v := by
  obtain ⟨hr,hi,rfl⟩ := hy
  rw [spec]
  refine ⟨mul_ne_zero hr hi,?_⟩
  simp only [fromPair,value,Rat.cast_div,Rat.cast_intCast,Int.cast_mul]
  have hr' : (y.1.2:ℝ)≠0 := by exact_mod_cast hr
  have hi' : (y.2.2:ℝ)≠0 := by exact_mod_cast hi
  field_simp

theorem embed_rep (r : Fraction) (hr : r.2≠0) : Represents (embed r) (value r:ℝ) := by
  rw [spec]; exact ⟨hr,by simp [embed,value]⟩

theorem mul_rep {u v a b} (ha : Represents u a) (hb : Represents v b) : Represents (mul u v) (a*b) := by
  obtain ⟨hu,rfl⟩ := (spec _ _).mp ha
  obtain ⟨hv,rfl⟩ := (spec _ _).mp hb
  rw [spec]
  refine ⟨mul_ne_zero hu hv,?_⟩
  simp only [mul,Int.cast_add,Int.cast_mul,Int.cast_ofNat,div_mul_div_comm]
  congr 1
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  linear_combination -(u.1.2:ℝ)*(v.1.2:ℝ)*hs

@[fun_prop] theorem mul_time : ComputableInPolyTime (fun z : Triple×Triple => mul z.1 z.2)
    (encPair encoding encoding) encoding := by unfold mul; fun_prop
@[fun_prop] theorem from_time : ComputableInPolyTime fromPair pairEnc encoding := by unfold fromPair; fun_prop
@[fun_prop] theorem to_time : ComputableInPolyTime toPair encoding pairEnc := by unfold toPair; fun_prop

def Height (b : ℕ) (x : Triple) := x.1.1.natAbs≤2^b ∧ x.1.2.natAbs≤2^b ∧ x.2.natAbs≤2^b

theorem mul_height {i j x y} (hx : Height i x) (hy : Height j y) : Height (i+j+2) (mul x y) := by
  obtain ⟨xa,xb,xd⟩ := hx
  obtain ⟨ya,yb,yd⟩ := hy
  have A := Nat.mul_le_mul xa ya
  have B := Nat.mul_le_mul xb yb
  have C := Nat.mul_le_mul xa yb
  have D := Nat.mul_le_mul xb ya
  have E := Nat.mul_le_mul xd yd
  have F := Int.natAbs_add_le (x.1.1*y.1.1) (3*x.1.2*y.1.2)
  have G := Int.natAbs_add_le (x.1.1*y.1.2) (x.1.2*y.1.1)
  simp only [Int.natAbs_mul] at F G
  change (x.1.1*y.1.1+3*x.1.2*y.1.2).natAbs≤_ ∧ (x.1.1*y.1.2+x.1.2*y.1.1).natAbs≤_ ∧ (x.2*y.2).natAbs≤_
  simp only [pow_add,Int.natAbs_mul]
  change _≤2^i*2^j*4 ∧ _≤2^i*2^j*4 ∧ _≤2^i*2^j*4
  change _≤_+3*x.1.2.natAbs*y.1.2.natAbs at F
  simp only [mul_assoc] at F
  rw [show 3*x.1.2*y.1.2=3*(x.1.2*y.1.2) by ring]
  have h4 : (2^i*2^j)+3*(2^i*2^j)=(2^i*2^j)*4 := by ring
  exact ⟨F.trans ((add_le_add A (Nat.mul_le_mul_left 3 B)).trans_eq h4),
    G.trans ((add_le_add C D).trans (by omega)),E.trans (by omega)⟩

def product : List Triple → Triple
  | [] => ((1,0),1)
  | x::xs => mul x (product xs)

theorem product_height (xs : List Triple) (b : ℕ) (h : ∀ x∈xs,Height b x) :
    Height ((b+2)*xs.length) (product xs) := by
  induction xs with
  | nil => simp [Height,product]
  | cons x xs ih =>
    have hh := mul_height (h x (by simp)) (ih (fun w hw => h w (by simp [hw])))
    simpa only [product,List.length_cons,Nat.mul_add,Nat.mul_one,add_comm,add_left_comm,add_assoc] using hh

@[simp] theorem mul_one (x : Triple) : mul x ((1,0),1)=x := by rcases x with ⟨⟨a,b⟩,d⟩; simp [mul]
@[simp] theorem one_mul (x : Triple) : mul ((1,0),1) x=x := by rcases x with ⟨⟨a,b⟩,d⟩; simp [mul]
theorem associative (x y z : Triple) : mul (mul x y) z=mul x (mul y z) := by
  ext <;> simp [mul] <;> ring

theorem product_append (xs ys : List Triple) : product (xs++ys)=mul (product xs) (product ys) := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih => simp only [List.cons_append,product,ih,associative]

theorem embed_correct {r x} (h : BinaryScatteringPreparation.Rep r x) : Represents (embed r) (x:ℝ) :=
  h.2 ▸ embed_rep r h.1

theorem zero_rep : Represents ((0,0),1) 0 := by simp [spec]
theorem one_rep : Represents ((1,0),1) 1 := by simp [spec]

end Color.ScalarProductField
