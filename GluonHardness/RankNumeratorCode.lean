import GluonHardness.RankTableStack
import Mathlib.Data.List.Forall2

namespace Color.RankTableStack
open ColoredTransformTable ColoredArrayConvolution ColoredRankedConvolution SeparableTreeVertices
open RankArrayProgram VertexArrayProgram ColoredRegisterSchedule
variable {R : Type} [Zero R] [Add R] [Sub R] [Mul R] {q m : ℕ}
abbrev add := Term.apply .add
abbrev mul := Term.apply .mul
abbrev conv := Term.apply .conv
abbrev current (i : Component) := Term.input (.current i)

def sumTerms (l : List Term) := l.foldr add (.input .zero)
def sumComponents (f : Component → Term) := sumTerms (List.ofFn fun a : Fin 8 =>
  sumTerms (List.ofFn fun u : Fin 4 => f (a,u)))

def cubicTerm (o : Component) := sumComponents fun i => sumComponents fun j =>
  add (conv (mul (.input (.left o i j)) (current i)) (current j))
    (conv (current i) (mul (.input (.right o i j)) (current j)))

def quarticTerm (o : Component) := sumComponents fun i => sumComponents fun j => sumComponents fun k =>
  mul (.input (.contact o i j k)) (conv (conv (current i) (current j)) (current k))

def numeratorTerm (o : Component) :=
  add (mul (.input .half) (cubicTerm o)) (mul (.input .sixth) (quarticTerm o))

def updateTerm (o : Component) (k : ℕ) :=
  Term.apply (.select k) (mul (.input .propagator) (numeratorTerm o)) (current o)

theorem sumTerms_eval (d : Data R q m) (b : Bank (Table R q m)) (l : List Term)
    (a : List (ArrayRun R q m)) (h : List.Forall₂ (fun t x => eval (load d b) t=x.result) l a) :
    eval (load d b) (sumTerms l)=(addAll a).result := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    change (zip (·+·) m _ _).result=(zip (·+·) m _ _).result
    unfold sumTerms at ih
    rw [h,ih]

private theorem relatedFn {A B : Type*} {n} (r : A → B → Prop) (f : Fin n → A) (g : Fin n → B)
    (h : ∀ i,r (f i) (g i)) : List.Forall₂ r (List.ofFn f) (List.ofFn g) := by
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp,fun i hi hj => ?_⟩
  simpa [List.get_eq_getElem] using h ⟨i,by simpa using hi⟩

theorem sumComponents_eval (d : Data R q m) (b : Bank (Table R q m)) (f : Component → Term)
    (g : Component → ArrayRun R q m) (h : ∀ i,eval (load d b) (f i)=(g i).result) :
    eval (load d b) (sumComponents f)=(sigma g).result := by
  apply sumTerms_eval
  apply relatedFn
  intro a
  apply sumTerms_eval
  exact relatedFn _ _ _ (fun i => h (a,i))

theorem cubic_term (d : Data R q m) (b : Bank (Table R q m)) (o : Component) :
    eval (load d b) (cubicTerm o)=(cubic d.weights (get b) o).result := by
  apply sumComponents_eval; intro i
  apply sumComponents_eval; intro j
  simp [add,mul,conv,current,eval,applyTable,load,correct,point,convolve,input]

theorem quartic_term (d : Data R q m) (b : Bank (Table R q m)) (o : Component) :
    eval (load d b) (quarticTerm o)=(quartic d.weights (get b) o).result := by
  apply sumComponents_eval; intro i
  apply sumComponents_eval; intro j
  apply sumComponents_eval; intro k
  simp [mul,conv,current,eval,applyTable,load,correct,point,convolve,input]

theorem numerator_term (d : Data R q m) (b : Bank (Table R q m)) (o : Component) :
    eval (load d b) (numeratorTerm o)=(numerator d b o).result := by
  simp [numeratorTerm,numerator,add,mul,eval,applyTable,load,cubic_term,quartic_term,point,constant,input]

theorem update_term (d : Data R q m) (b : Bank (Table R q m)) (o : Component) (k : ℕ) :
    eval (load d b) (updateTerm o k)=(update d k b o).result := by
  simp [updateTerm,update,mul,current,eval,applyTable,load,numerator_term,point,input]

/-- A single constant bounds all queues of instructions for every multiplicity,
rank and label dimension. Only the immediate argument of the final select varies. -/
def sizeLimit (f : Component → ℕ) := (∑ o : Component,f o)+8

private theorem sizeLimit_spec (f : Component → ℕ) (o : Component) : f o+8≤sizeLimit f :=
  Nat.add_le_add_right (Finset.single_le_sum (s:=Finset.univ) (f:=f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)) 8

abbrev stageLimit := sizeLimit (fun o => (compile (numeratorTerm o)).length)

theorem numerator_size (o : Component) : (compile (numeratorTerm o)).length+8≤stageLimit :=
  sizeLimit_spec (fun i => (compile (numeratorTerm i)).length) o

private theorem wrapper_size (t : Term) (o : Component) (k : ℕ) :
    (compile (.apply (.select k) (mul (.input .propagator) t) (current o))).length≤(compile t).length+8 := by
  simp only [mul,current,compile,List.length_append,List.length_cons,List.length_nil]; omega

theorem update_size (o : Component) (k : ℕ) : (compile (updateTerm o k)).length≤stageLimit := by
  exact (wrapper_size (numeratorTerm o) o k).trans (numerator_size o)

end Color.RankTableStack
