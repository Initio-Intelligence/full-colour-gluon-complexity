import Mathlib.LinearAlgebra.Lagrange

/-! Shared finite-parent coordinate semantics, independent of complexity encodings. -/
namespace EncodedParentCoordinates
open scoped BigOperators

def step (parents : List ℕ) (a : ℕ) : ℕ :=
  if a<4 then a else min (parents[a-4]?.getD 0) (a-1)

def ancestor (parents : List ℕ) (a fuel : ℕ) : ℕ := (step parents)^[fuel] a

theorem step_le (parents : List ℕ) (a : ℕ) : step parents a≤a := by
  unfold step
  split_ifs
  · omega
  · exact (Nat.min_le_right _ _).trans (Nat.sub_le _ _)

theorem step_lt (parents : List ℕ) (a : ℕ) (ha : 4≤a) : step parents a<a := by
  have h := Nat.min_le_right (parents[a-4]?.getD 0) (a-1)
  simp only [step,show ¬a<4 by omega,ite_false]
  omega

theorem ancestor_le (parents : List ℕ) (a fuel : ℕ) : ancestor parents a fuel≤a := by
  induction fuel with
  | zero => exact le_refl _
  | succ fuel ih =>
    simpa only [ancestor,Function.iterate_succ_apply'] using
      (step_le parents (ancestor parents a fuel)).trans ih

theorem ancestor_hard_fixed (parents : List ℕ) (a fuel : ℕ) (ha : a<4) :
    ancestor parents a fuel=a := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    simp only [ancestor] at ih ⊢
    rw [Function.iterate_succ_apply',ih]
    simp [step,ha]

section Ring
variable {R : Type*} [CommRing R]

def term (x : R) (a : ℕ) : R := if a<4 then 0 else x^(a-3)

def expanded (parents : List ℕ) (hard : ℕ → R) (x : R) (a fuel : ℕ) : R :=
  hard (ancestor parents a fuel)+∑ i ∈ Finset.range fuel, term x (ancestor parents a i)

def reference (parents : List ℕ) (hard : ℕ → R) (x : R) (a : ℕ) : R :=
  if a<4 then hard a else reference parents hard x (step parents a)+x^(a-3)
termination_by a
decreasing_by exact step_lt parents a (by omega)

theorem expanded_succ (parents : List ℕ) (hard : ℕ → R) (x : R) (a fuel : ℕ) :
    expanded parents hard x a (fuel+1) =
      expanded parents hard x (step parents a) fuel+term x a := by
  unfold expanded
  rw [Finset.sum_range_succ']
  simp only [ancestor,Function.iterate_succ_apply,Function.iterate_zero, id_eq]
  ring

theorem expanded_hard (parents : List ℕ) (hard : ℕ → R) (x : R) (a fuel : ℕ)
    (ha : a<4) : expanded parents hard x a fuel=hard a := by
  simp [expanded,ancestor_hard_fixed parents a _ ha,term,ha]

theorem expanded_eq_reference (parents : List ℕ) (hard : ℕ → R) (x : R)
    (a fuel : ℕ) (ha : a≤fuel) : expanded parents hard x a fuel=reference parents hard x a := by
  induction fuel generalizing a with
  | zero =>
    have hz : a=0 := by omega
    subst a
    rw [reference]
    simp [expanded,ancestor]
  | succ fuel ih =>
    by_cases hsmall : a<4
    · rw [expanded_hard parents hard x a _ hsmall,reference.eq_def parents hard x a]
      simp only [hsmall,ite_true]
    · rw [expanded_succ,ih (step parents a) (by have := step_lt parents a (by omega); omega),
        reference.eq_def parents hard x a]
      simp only [term,hsmall,ite_false]

end Ring
/-- Sparse coefficient lists: exponent zero is the final hard coordinate. -/
def hardRe (a : ℕ) : ℤ := if a=2 then 1 else if a=3 then -1 else 0
def hardIm (a : ℕ) : ℤ := if a=0 then 1 else if a=1 then -1 else 0

def realTerms (parents : List ℕ) (a : ℕ) : List (ℤ × ℕ) :=
  (hardRe (ancestor parents a a),0)::(List.range a).map (fun i =>
    let b := ancestor parents a i
    if b<4 then (0,0) else (1,b-3))

def imagTerms (parents : List ℕ) (a : ℕ) : List (ℤ × ℕ) :=
  [(hardIm (ancestor parents a a),0)]

def evalTerms (terms : List (ℤ × ℕ)) (x : ℤ) : ℤ :=
  (terms.map (fun t => t.1*(List.replicate t.2 x).prod)).sum

noncomputable def termPolynomial (terms : List (ℤ × ℕ)) : Polynomial ℤ :=
  (terms.map (fun t => Polynomial.C t.1*Polynomial.X^t.2)).sum

theorem evalTerms_correct (ts : List (ℤ × ℕ)) (x : ℤ) :
    evalTerms ts x=(termPolynomial ts).eval x := by
  unfold evalTerms termPolynomial
  change _ = (Polynomial.evalRingHom x) _
  rw [map_list_sum]
  simp [List.map_map,Function.comp_def]

theorem realTerms_eval (parents : List ℕ) (a : ℕ) (x : ℤ) :
    evalTerms (realTerms parents a) x=expanded parents hardRe x a a := by
  unfold evalTerms realTerms expanded
  simp only [List.map_cons,List.sum_cons,List.prod_replicate,pow_zero,mul_one,List.map_map]
  congr 1
  rw [← List.sum_toFinset _ List.nodup_range]
  have hr : (List.range a).toFinset=Finset.range a := by ext i; simp
  rw [hr]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [Function.comp_def]
  split_ifs with h
  · simp [term,h]
  · simp [term,h]

theorem imagTerms_eval (parents : List ℕ) (a : ℕ) (x : ℤ) :
    evalTerms (imagTerms parents a) x=hardIm (ancestor parents a a) := by
  simp [evalTerms,imagTerms]

def coordinate (parents : List ℕ) (a : ℕ) (x : ℤ) : ℤ × ℤ :=
  (evalTerms (realTerms parents a) x,evalTerms (imagTerms parents a) x)

def outerLegal (parentsZ parentsW : List ℕ) (n : ℕ) (x : ℤ) : Bool :=
  (List.range n).all (fun k => (List.range (4+k)).all (fun i =>
    decide (coordinate parentsZ (4+k) x≠coordinate parentsZ i x) &&
    decide (coordinate parentsW (4+k) x≠coordinate parentsW i x)))

/-- Twice the affine real-slice coordinate; clearing its fixed denominator preserves equality. -/
def sliceCoordinate (parentsZ parentsW : List ℕ) (a : ℕ) (x s : ℤ) : ℤ × ℤ :=
  let z := coordinate parentsZ a x
  let v := coordinate parentsW a x
  (z.1+v.1+(z.2-v.2)*s,z.2+v.2-(z.1-v.1)*s)

def innerLegal (parentsZ parentsW : List ℕ) (n : ℕ) (x s : ℤ) : Bool :=
  (List.range n).all (fun k => (List.range (4+k)).all (fun i =>
    decide (sliceCoordinate parentsZ parentsW (4+k) x s≠sliceCoordinate parentsZ parentsW i x s)))

def outerCount (n : ℕ) : ℕ := 2*(4+n)*n*(n+1)+1
def innerCount (n : ℕ) : ℕ := 2*(4+n)*n+1

def outerNodes (parentsZ parentsW : List ℕ) (n : ℕ) : List ℕ :=
  ((List.range (2*outerCount n+1)).filter (fun x : ℕ => outerLegal parentsZ parentsW n (x : ℤ))).take (outerCount n)

def innerNodes (parentsZ parentsW : List ℕ) (n : ℕ) (x : ℤ) : List ℕ :=
  ((List.range (2*innerCount n+1)).filter (fun s : ℕ => innerLegal parentsZ parentsW n x (s : ℤ))).take (innerCount n)

end EncodedParentCoordinates
