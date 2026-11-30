import GluonHardness.GaussianRationalDeterminant

/-! A binary Turing algorithm for the regulated matrix-unit trace sum. -/
namespace BinaryMatrixUnitEvaluator
open Turing.MultiTapeTM BinaryGaussianArithmetic
abbrev Leg := (ℕ × ℕ) × G
abbrev Input := List Leg
abbrev legEnc := encPair (encPair encUnary encUnary) enc
abbrev inputEnc := encList legEnc
abbrev un (e : α ↪ List Bool) := encPair e encUnary
abbrev withG (e : α ↪ List Bool) := encPair e enc

def leg (s : Input) (i : ℕ) : Leg := s.getD i ((0,0),integer 0)
def neg (v : G) := minus (integer 0) v
def add (u v : G) := minus u (neg v)
def pnt (t : ℕ) := integer ((t+1:ℕ):ℤ)
def pr (n : ℕ) (f : ℕ → G) := listProd ((List.range n).map f)
def mat (n : ℕ) (f : ℕ → ℕ → G) := (List.range n).map (fun i => (List.range n).map (f i))

def diff (s : Input) (i j : ℕ) := minus (leg s i).2 (leg s j).2
def gap (s : Input) (d : G) (i j : ℕ) := minus (diff s i j) d
def kernel (s : Input) (d : G) (i j : ℕ) :=
  if (leg s i).1.2=(leg s j).1.1 then inverse (gap s d i j) else integer 0

def left (s : Input) (d : G) (j : ℕ) :=
  times (neg (pr s.length (fun i => if (leg s i).1.2=(leg s j).1.1 then neg (gap s d i j) else integer 1)))
    (pr s.length (fun k => if (leg s k).1.1=(leg s j).1.1 ∧ k≠j then inverse (diff s j k) else integer 1))
def right (s : Input) (d : G) (i : ℕ) :=
  times (pr s.length (fun j => if (leg s j).1.1=(leg s i).1.2 then gap s d i j else integer 1))
    (pr s.length (fun k => if (leg s k).1.2=(leg s i).1.2 ∧ k≠i then inverse (diff s i k) else integer 1))

def correction (s : Input) (d : G) (r i j : ℕ) :=
  let a := kernel s d i j
  minus (if i=j ∧ i≠r then integer 1 else integer 0)
    (times (times (left s d i) (right s d i)) (times a a))

def sample (s : Input) (d : G) (r : ℕ) :=
  times (times (integer (if s.length%2=0 then 1 else -1))
    (GaussianRationalDeterminant.run (mat s.length (kernel s d))))
    (GaussianRationalDeterminant.run (mat s.length (correction s d r)))

def qval (s : Input) (d : G) := pr s.length (fun i => pr s.length (fun j =>
  if i=j then integer 1 else gap s d i j))

def eligible (s : Input) (t : ℕ) := (List.range s.length).all (fun i =>
  (List.range s.length).all (fun j => decide ((gap s (pnt t) i j).1≠(0,0))))
def nodes (s : Input) :=
  let n := s.length
  (List.range (n*n+(n*(n-1)-n)+1)).filter (eligible s)

def weight (ts : List ℕ) (t : ℕ) := listProd (ts.map (fun j =>
  if j=t then integer 1 else times (inverse (minus (pnt t) (pnt j))) (neg (pnt j))))

def balanced (s : Input) (q : ℕ) := (List.range q).all (fun c =>
  decide ((s.filter (fun l => decide (l.1.2=c))).length=(s.filter (fun l => decide (l.1.1=c))).length))

def run (s : Input) (q r : ℕ) :=
  if balanced s q then
    let ts := nodes s
    times (listSum (ts.map (fun t => times (times (qval s (pnt t)) (sample s (pnt t) r)) (weight ts t))))
      (inverse (qval s (integer 0)))
  else integer 0

end BinaryMatrixUnitEvaluator
