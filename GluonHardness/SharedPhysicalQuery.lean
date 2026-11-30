import Std

/-! Portable executable query data.  No real numbers, Mathlib, choice, or
complexity axioms occur in this shared source. -/
namespace SharedPhysicalQuery

abbrev Vec4 := Int × Int × Int × Int
abbrev Query := (Int × List Vec4) × Nat
abbrev Input := (Nat × List Vec4) × Nat

def add (u v : Vec4) : Vec4 :=
  (u.1+v.1,u.2.1+v.2.1,u.2.2.1+v.2.2.1,u.2.2.2+v.2.2.2)
def neg (v : Vec4) : Vec4 := (-v.1,-v.2.1,-v.2.2.1,-v.2.2.2)
def scale (s : Int) (v : Vec4) : Vec4 :=
  (s*v.1,s*v.2.1,s*v.2.2.1,s*v.2.2.2)
def normSq (v : Vec4) : Int := v.1*v.1-v.2.1*v.2.1-v.2.2.1*v.2.2.1-v.2.2.2*v.2.2.2

/-- Unary-exponent product: the explicit binary output has linear length in n. -/
def powTwo (n : Nat) : Int := (List.replicate n (2 : Int)).foldl (· * ·) 1

def softNumerators (k : Nat) (zs : List Vec4) : List Vec4 :=
  zs.zipIdx.map (fun zi => scale (powTwo (k*(zs.length-(zi.2+1)))) zi.1)

def sumInts (xs : List Int) : Int := xs.foldl (· + ·) 0

def outgoingNumerator (D : Int) (soft : List Vec4) : Vec4 :=
  (2*D+sumInts (soft.map Prod.fst),sumInts (soft.map (fun v => v.2.1)),
    sumInts (soft.map (fun v => v.2.2.1)),sumInts (soft.map (fun v => v.2.2.2)))

/-- Literal cleared rational recoil. No division or search is hidden here. -/
def fromParts (D : Int) (Q : Vec4) (soft : List Vec4) : Int × List Vec4 :=
  let r := 2*(Q.1-Q.2.2.1)
  let d := D*r
  let a := scale (normSq Q) (1,0,1,0)
  (d,[neg a,add (neg (scale r Q)) a,(d,d,0,0),(d,-d,0,0)] ++ soft.map (scale r))

def raw (k : Nat) (zs : List Vec4) : Int × List Vec4 :=
  let D := 4*powTwo (k*zs.length)
  let soft := softNumerators k zs
  fromParts D (outgoingNumerator D soft) soft

/-- Canonical sign only; fractions need not be reduced. Zero denominators are
left total and are excluded by the semantic admissibility proof. -/
def positiveDenominator (q : Int × List Vec4) : Int × List Vec4 :=
  if q.1 < 0 then (-q.1,q.2.map neg) else q

def compile (input : Input) : Query :=
  (positiveDenominator (raw input.1.1 input.1.2),input.2)

theorem raw_length (k : Nat) (zs : List Vec4) : (raw k zs).2.length=4+zs.length := by
  simp [raw,fromParts,softNumerators]
  omega

theorem positiveDenominator_length (q : Int × List Vec4) :
    (positiveDenominator q).2.length=q.2.length := by
  unfold positiveDenominator
  split <;> simp

theorem compile_precision (input : Input) : (compile input).2=input.2 := rfl

theorem compile_length (input : Input) : (compile input).1.2.length=4+input.1.2.length := by
  simp only [compile,positiveDenominator_length,raw_length]

example : compile ((0,[]),10) =
    ((64,[(-64,0,-64,0),(-64,0,64,0),(64,64,0,0),(64,-64,0,0)]),10) := by decide

example : compile ((1,[(4,0,0,4)]),7) =
    ((320,[(-384,0,-384,0),(-416,0,384,-160),(320,320,0,0),(320,-320,0,0),(160,0,0,160)]),7) := by decide

#print axioms compile
#print axioms compile_length
end SharedPhysicalQuery
