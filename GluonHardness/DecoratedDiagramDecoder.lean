import GluonHardness.DecoratedDiagramWord

namespace Color.DecoratedDiagramDecoder
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeScalarMonomials SeparableTreeVertices
open InclusiveScalarMonomials DecoratedDiagramWord

/-- Reading the stack from its bottom reconstructs the postfix input prefix. -/
def history {n} : List (Branch n) → List (Letter n)
  | [] => []
  | b::l => history l ++ word b.tree b.out b.assignment

theorem push_history {n} (l : List (Branch n)) (x : Letter n) (s : List (Branch n))
    (hs : push l x=some s) : history s=history l++[x] := by
  rcases x with ⟨i|b,o⟩
  · simp only [push,Option.some.injEq] at hs; subst s; rfl
  · cases b
    · cases l with
      | nil => contradiction
      | cons u l =>
        cases l with
        | nil => contradiction
        | cons t rest =>
          simp only [push,Option.some.injEq] at hs; subst s
          simp only [history,word,List.append_assoc]
    · cases l with
      | nil => contradiction
      | cons v l =>
        cases l with
        | nil => contradiction
        | cons u l =>
          cases l with
          | nil => contradiction
          | cons t rest =>
            simp only [push,Option.some.injEq] at hs; subst s
            simp only [history,word,List.append_assoc]

@[simp] theorem failed {n} (w : List (Letter n)) : w.foldl step none=none := by
  induction w <;> simp_all [step]

theorem success {n} (w : List (Letter n)) (l s : List (Branch n))
    (h : w.foldl step (some l)=some s) : history s=history l++w := by
  induction w generalizing l with
  | nil => cases h; simp
  | cons x w ih =>
    cases hx : push l x with
    | none => simp [step,hx] at h
    | some l' =>
      simp only [List.foldl_cons,step,Option.bind_some,hx] at h
      rw [ih l' h,push_history l x l' hx,List.append_assoc,List.singleton_append]

def acceptable {n} (r : Fin n) (c : Fin n → ColorIndex) (b : Branch n) : Bool :=
  DiagramCounter.ordered b.tree && decide b.tree.leaves.Nodup &&
    decide (b.tree.leaves.toFinset=Finset.univ.erase r) && decide (b.out.1=c r)

theorem acceptable_iff {n} (r : Fin n) (c : Fin n → ColorIndex) (b : Branch n) :
    acceptable r c b=true ↔ b.tree∈diagrams (Finset.univ.erase r) ∧ b.out.1=c r := by
  simp only [acceptable,Bool.and_eq_true,decide_eq_true_eq,DiagramCounter.ordered_iff,mem_diagrams]
  tauto

def extract {n} (r : Fin n) (c : Fin n → ColorIndex) (w : List (Letter n)) : Option (Term r) :=
  match w.foldl step (some []) with
  | some [b] => if h : acceptable r c b=true then
      some ⟨⟨b.tree,((acceptable_iff r c b).mp h).1⟩,b.out.2,b.assignment⟩ else none
  | _ => none

theorem extract_tokens {n} (r : Fin n) (c : Fin n → ColorIndex) (j : Term r) :
    extract r c (tokens r c j)=some j := by
  obtain ⟨⟨t,ht⟩,i,s⟩ := j
  let b : Branch n := ⟨t,(c r,i),s⟩
  have h : acceptable r c b=true := (acceptable_iff r c b).mpr ⟨ht,rfl⟩
  unfold extract tokens
  simp only [word_stack]
  exact dif_pos h

theorem tokens_extract {n} (r : Fin n) (c : Fin n → ColorIndex) (w : List (Letter n)) (j : Term r)
    (h : extract r c w=some j) : tokens r c j=w := by
  unfold extract at h
  split at h
  · rename_i b hs
    split at h
    · rename_i ha
      cases h
      have he := success w [] [b] hs
      have hc := ((acceptable_iff r c b).mp ha).2
      simpa only [tokens,←hc,Prod.eta,history,List.nil_append] using he
    · contradiction
  · contradiction

theorem valid {n} (r : Fin n) (c : Fin n → ColorIndex) (w : List (Letter n)) (j : Term r) :
    extract r c w=some j ↔ w=tokens r c j :=
  ⟨fun h => (tokens_extract r c w j h).symm,fun h => h ▸ extract_tokens r c j⟩

end Color.DecoratedDiagramDecoder
