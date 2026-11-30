import GluonHardness.PhysicalColorLieWords

noncomputable section
namespace Color.PhysicalColorWordExpansion
open FourGluonSeed PhysicalColorLieWords
open scoped Matrix

inductive Shape (α : Type) where
  | leaf (i : α)
  | join (left right : Shape α)
deriving DecidableEq

def labels {α} : Shape α → List α
  | .leaf i => [i]
  | .join t u => labels t ++ labels u

def color {α} (c : α → ColorIndex) : Shape α → Ket
  | .leaf i => basis (c i)
  | .join t u => bracket (color c t) (color c u)

abbrev Words (α : Type) := List (ℂ × List α)
def negate {α} (x : Words α) : Words α := x.map (fun (a,w) => (-a,w))
def prefixWords {α} (z : ℂ × List α) (x : Words α) : Words α := x.map (fun (b,w) => (z.1*b,z.2++w))
def concat {α} (x y : Words α) : Words α := x.flatMap (fun z => prefixWords z y)

def matrices {α} (c : α → ColorIndex) (x : Words α) : Matrix ColorIndex ColorIndex ℂ :=
  (x.map (fun z => z.1 • (z.2.map (rightGen ∘ c)).prod)).sum

@[simp] theorem mat_append {α} (c : α → ColorIndex) (x y : Words α) :
    matrices c (x++y)=matrices c x+matrices c y := by simp [matrices]

theorem mat_negate {α} (c : α → ColorIndex) (x : Words α) : matrices c (negate x)= -matrices c x := by
  induction x with
  | nil => simp [negate,matrices]
  | cons z xs ih =>
    obtain ⟨a,w⟩ := z
    simp only [negate,List.map_cons,matrices,List.sum_cons,neg_smul,neg_add_rev] at *
    rw [ih,add_comm]

theorem mat_prefix {α} (c : α → ColorIndex) (z : ℂ×List α) (x : Words α) :
    matrices c (prefixWords z x)=(z.1 • (z.2.map (rightGen ∘ c)).prod)*matrices c x := by
  induction x with
  | nil => simp [prefixWords,matrices]
  | cons h xs ih =>
    obtain ⟨a,w⟩ := h
    simp only [prefixWords,List.map_cons,matrices,List.sum_cons,List.map_append,List.prod_append,
      Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul] at *
    rw [ih,mul_comm z.1 a]

theorem mat_concat {α} (c : α → ColorIndex) (x y : Words α) :
    matrices c (concat x y)=matrices c x*matrices c y := by
  induction x with
  | nil => simp [matrices,concat]
  | cons z xs ih =>
    change matrices c (prefixWords z y++concat xs y)=_
    rw [mat_append,mat_prefix,ih,←Matrix.add_mul]; rfl

def expansion {α} : Shape α → Words α
  | .leaf i => [(1,[i])]
  | .join t u => concat (expansion t) (expansion u) ++ negate (concat (expansion u) (expansion t))

theorem represents {α} (c : α → ColorIndex) (t : Shape α) :
    matrices c (expansion t)=action (color c t) := by
  induction t with
  | leaf i => simp [expansion,matrices,color,basis_action]
  | join t u ht hu => rw [expansion,mat_append,mat_negate,mat_concat,mat_concat,ht,hu,color,action_bracket,sub_eq_add_neg]

/-- Move the distinguished color to the first slot of a left-nested chain.
The coefficient list depends on the tree and the labels alone. -/
def anchored {α} [DecidableEq α] (a : α) : Shape α → Words α
  | .leaf _ => [(1,[])]
  | .join t u => if a∈labels t then concat (anchored a t) (expansion u)
    else negate (concat (anchored a u) (expansion t))

theorem chain {α} [DecidableEq α] (c : α → ColorIndex) (a : α) (t : Shape α) (ha : a∈labels t) :
    color c t=basis (c a) ᵥ* matrices c (anchored a t) := by
  induction t with
  | leaf i =>
    obtain rfl : a=i := by simpa [labels] using ha
    simp [color,anchored,matrices]
  | join t u ht hu =>
    by_cases h : a∈labels t
    · rw [anchored,if_pos h,mat_concat,represents,←Matrix.vecMul_vecMul,←ht h]; rfl
    · have h' : a∈labels u := (List.mem_append.mp ha).resolve_left h
      rw [anchored,if_neg h,mat_negate,mat_concat,represents,Matrix.vecMul_neg,←Matrix.vecMul_vecMul,←hu h']
      exact skew _ _

private theorem in_concat {α} {x y : Words α} {z : ℂ×List α} (h : z∈concat x y) :
    ∃ l∈x,∃ r∈y,z.2=l.2++r.2 := by
  obtain ⟨l,hl,hz⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨b,r⟩,hr,rfl⟩ := List.mem_map.mp hz
  exact ⟨l,hl,(b,r),hr,rfl⟩

private theorem in_negate {α} {x : Words α} {z : ℂ×List α} (h : z∈negate x) :
    ∃ k∈x,z.2=k.2 := by
  obtain ⟨⟨b,r⟩,hr,rfl⟩ := List.mem_map.mp h
  exact ⟨(b,r),hr,rfl⟩

theorem perm_expansion {α} (t : Shape α) {z} (hz : z∈expansion t) : z.2.Perm (labels t) := by
  induction t generalizing z with
  | leaf i => simp only [expansion,List.mem_singleton] at hz; subst z; rfl
  | join t u ht hu =>
    rcases List.mem_append.mp hz with h|h
    · obtain ⟨l,hl,r,hr,he⟩ := in_concat h
      rw [he]; exact (ht hl).append (hu hr)
    · obtain ⟨k,hk,hz⟩ := in_negate h
      obtain ⟨l,hl,r,hr,he⟩ := in_concat hk
      rw [hz,he]; exact ((hu hl).append (ht hr)).trans List.perm_append_comm

theorem perm_anchored {α} [DecidableEq α] (a : α) (t : Shape α) (ha : a∈labels t) {z} (hz : z∈anchored a t) :
    (a::z.2).Perm (labels t) := by
  induction t generalizing z with
  | leaf i =>
    obtain rfl : a=i := by simpa [labels] using ha
    simp only [anchored,List.mem_singleton] at hz; subst z; rfl
  | join t u ht hu =>
    by_cases h : a∈labels t
    · rw [anchored,if_pos h] at hz
      obtain ⟨l,hl,r,hr,he⟩ := in_concat hz
      rw [he]; exact (ht h hl).append (perm_expansion u hr)
    · have h' : a∈labels u := (List.mem_append.mp ha).resolve_left h
      rw [anchored,if_neg h] at hz
      obtain ⟨k,hk,hz⟩ := in_negate hz
      obtain ⟨l,hl,r,hr,he⟩ := in_concat hk
      rw [hz,he]; exact ((hu h' hl).append (perm_expansion t hr)).trans List.perm_append_comm

end Color.PhysicalColorWordExpansion
