import GluonHardness.PhysicalSeparatedVertices

noncomputable section
namespace Color.PhysicalTreeColorExpansion
open FourGluonSeed TreeComplexAmplitude PhysicalColorWordExpansion PhysicalSeparatedVertices
open TreeAmplitudeModel PhysicalColorLieWords

abbrev Entry (α : Type) := Shape α × C4
def value {α} (c : α → ColorIndex) (x : Entry α) := pureCurrent (color c x.1) x.2
def total {α} (c : α → ColorIndex) (xs : List (Entry α)) := (xs.map (value c)).sum

def twoEntry {α} (p q : R4) (x y : Entry α) : Entry α := (.join x.1 y.1,cubic p q x.2 y.2)
def threeEntries {α} (x y z : Entry α) : List (Entry α) :=
  [(.join x.1 (.join y.1 z.1),first x.2 y.2 z.2),(.join y.1 (.join x.1 z.1),second x.2 y.2 z.2),
    (.join z.1 (.join x.1 y.1),third x.2 y.2 z.2)]

def pairList {α} (p q : R4) (xs ys : List (Entry α)) :=
  xs.flatMap (fun x => ys.map (twoEntry p q x))
def tripleList {α} (xs ys zs : List (Entry α)) :=
  xs.flatMap (fun x => ys.flatMap (fun y => zs.flatMap (threeEntries x y)))

private theorem map_sum {α} (F : CCurrent → CCurrent)
    (lin : ∀ B C (r s : ℂ),F (r • B+s • C)=r • F B+s • F C) (G : α → CCurrent) (l : List α) :
    F (l.map G).sum=(l.map (fun x => F (G x))).sum := by
  induction l with
  | nil => simpa using lin 0 0 0 0
  | cons h t ih =>
    simp only [List.map_cons,List.sum_cons]
    have hh := lin (G h) (t.map G).sum 1 1
    simpa only [one_smul,ih] using hh

private theorem sum_flat {α β} (f : β → CCurrent) (g : α → List β) (l : List α) :
    ((l.flatMap g).map f).sum=(l.map (fun x => ((g x).map f).sum)).sum := by
  induction l <;> simp_all

theorem total_two {α} (c : α → ColorIndex) (p q : R4) (xs ys : List (Entry α)) :
    total c (pairList p q xs ys)=join2 p q (total c xs) (total c ys) := by
  unfold total pairList; rw [sum_flat]
  rw [map_sum (fun B => join2 p q B (List.map (value c) ys).sum)
    (fun B C r s => join2_linear_left p q B C _ r s)]
  apply congrArg List.sum; apply List.map_congr_left; intro x _
  rw [map_sum (join2 p q (value c x)) (fun B C r s => join2_linear_right p q _ B C r s),List.map_map]
  apply congrArg List.sum; apply List.map_congr_left; intro y _
  exact (two p q _ _ _ _).symm

theorem total_three {α} (c : α → ColorIndex) (xs ys zs : List (Entry α)) :
    total c (tripleList xs ys zs)=join3 (total c xs) (total c ys) (total c zs) := by
  unfold total tripleList
  rw [sum_flat,map_sum (fun B => join3 B (ys.map (value c)).sum (zs.map (value c)).sum)
    (fun B C r s => join3_linear_first B C _ _ r s)]
  apply congrArg List.sum; apply List.map_congr_left; intro x _
  rw [sum_flat,map_sum (fun B => join3 (value c x) B (zs.map (value c)).sum)
    (fun B C r s => join3_linear_second _ B C _ r s)]
  apply congrArg List.sum; apply List.map_congr_left; intro y _
  rw [sum_flat,map_sum (join3 (value c x) (value c y)) (fun B C r s => join3_linear_third _ _ B C r s)]
  apply congrArg List.sum; apply List.map_congr_left; intro z _
  simp only [threeEntries,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero,←add_assoc]
  exact (three _ _ _ _ _ _).symm

def scaled {α} (a : ℝ) (xs : List (Entry α)) : List (Entry α) := xs.map (fun x => (x.1,(a:ℂ) • x.2))
theorem total_scaled {α} (c : α → ColorIndex) (a : ℝ) (xs : List (Entry α)) :
    total c (scaled a xs)=a • total c xs := by
  induction xs with
  | nil => simp [scaled,total]
  | cons x xs ih =>
    simp only [scaled,total,List.map_cons,List.sum_cons,smul_add] at *
    rw [ih]; congr 1
    funext i μ
    simp only [value,pureCurrent,Pi.smul_apply,smul_eq_mul,Complex.real_smul]; ring

/-- The entries of this expansion depend only on momenta, waves and the tree.
The color assignment is supplied only when evaluating the expansion. -/
def terms {n : ℕ} (p : Fin n → R4) (ε : Fin n → C4) : TreeAmplitudeModel.Tree n → Bool → List (Entry (Fin n))
  | .leaf i,_ => [(.leaf i,ε i)]
  | .cubic t u,amp =>
    let xs := pairList (t.momentum p) (u.momentum p) (terms p ε t false) (terms p ε u false)
    if amp then xs else scaled (propagator p (.cubic t u)) xs
  | .quartic t u v,amp =>
    let xs := tripleList (terms p ε t false) (terms p ε u false) (terms p ε v false)
    if amp then xs else scaled (propagator p (.quartic t u v)) xs

theorem correctness {n : ℕ} (p : Fin n → R4) (ε : Fin n → C4) (c : Fin n → ColorIndex)
    (t : TreeAmplitudeModel.Tree n) (amp : Bool) :
    total c (terms p ε t amp) = if amp then amputated p ε c t else current p ε c t := by
  induction t generalizing amp with
  | leaf i =>
    cases amp <;> simpa only [terms,total,List.map_singleton,List.sum_singleton,value,color,amputated,current,Bool.false_eq_true,ite_false,ite_true] using
      (funext fun a => basis_leaf (c i) a (ε i))
  | cubic t u ht hu =>
    cases amp <;> simp only [terms,Bool.false_eq_true,ite_false,ite_true,total_scaled,total_two,ht false,hu false,
      current,amputated,propagator]
  | quartic t u v ht hu hv =>
    cases amp <;> simp only [terms,Bool.false_eq_true,ite_false,ite_true,total_scaled,total_three,ht false,hu false,hv false,
      current,amputated,propagator]

end Color.PhysicalTreeColorExpansion
