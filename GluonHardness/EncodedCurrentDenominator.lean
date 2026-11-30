import GluonHardness.EncodedParentCoordinates

/-! Executable finite denominator products in integer/Gaussian arithmetic. -/
namespace EncodedCurrentDenominator
open EncodedParentCoordinates

abbrev Gaussian := Int × Int
abbrev GaussianFraction := (Int × Int) × (Int × Int)

def sub (z w : Gaussian) : Gaussian := (z.1-w.1,z.2-w.2)
def conj (z : Gaussian) : Gaussian := (z.1,-z.2)
def mul (z w : Gaussian) : Gaussian := (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)
def normSq (z : Gaussian) : Int := z.1*z.1+z.2*z.2

def product (zs : List Gaussian) : Gaussian := zs.foldr mul (1,0)

def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (fun k => (List.range (4+k)).map (fun i => (k,i)))

def outerFactor (pz pw : List Nat) (x : Int) (ki : Nat × Nat) : Gaussian :=
  mul (sub (coordinate pz (4+ki.1) x) (coordinate pz ki.2 x))
    (conj (sub (coordinate pw (4+ki.1) x) (coordinate pw ki.2 x)))

def outer (pz pw : List Nat) (n : Nat) (x : Int) : Gaussian :=
  product ((pairs n).map (outerFactor pz pw x))

def innerFactor (pz pw : List Nat) (x s : Int) (ki : Nat × Nat) : Int :=
  normSq (sub (sliceCoordinate pz pw (4+ki.1) x s) (sliceCoordinate pz pw ki.2 x s))

def innerNumerator (pz pw : List Nat) (n : Nat) (x s : Int) : Int :=
  ((pairs n).map (innerFactor pz pw x s)).prod

def innerDenominator (n : Nat) : Int := (List.replicate (pairs n).length (4 : Int)).prod

def innerFraction (pz pw : List Nat) (n : Nat) (x s : Int) : GaussianFraction :=
  ((innerNumerator pz pw n x s,innerDenominator n),(0,1))

def outerFraction (pz pw : List Nat) (n : Nat) (x : Int) : GaussianFraction :=
  let z := outer pz pw n x
  ((z.1,1),(z.2,1))

theorem pairs_succ (n : Nat) : pairs (n+1)=pairs n++(List.range (4+n)).map (fun i => (n,i)) := by
  simp [pairs,List.range_succ,List.flatMap_append]

theorem mem_pairs {n k i : Nat} : (k,i)∈pairs n ↔ k<n ∧ i<4+k := by
  simp [pairs]

theorem innerDenominator_pos (n : Nat) : 0 < innerDenominator n := by
  simp only [innerDenominator,List.prod_replicate]
  positivity

theorem pair_count (n : Nat) : 2*(pairs n).length=n*(n+7) := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    rw [pairs_succ,List.length_append,List.length_map,List.length_range]
    nlinarith

theorem innerFraction_valid (pz pw : List Nat) (n : Nat) (x s : Int) :
    (innerFraction pz pw n x s).1.2≠0 ∧ (innerFraction pz pw n x s).2.2≠0 :=
  ⟨ne_of_gt (innerDenominator_pos n), by change (1 : Int)≠0; norm_num⟩

theorem outerFraction_valid (pz pw : List Nat) (n : Nat) (x : Int) :
    (outerFraction pz pw n x).1.2≠0 ∧ (outerFraction pz pw n x).2.2≠0 := by
  simp [outerFraction]

#print axioms pair_count
#print axioms innerFraction_valid
#print axioms outerFraction_valid

#print axioms outer
#print axioms innerFraction
#print axioms innerDenominator_pos
end EncodedCurrentDenominator
