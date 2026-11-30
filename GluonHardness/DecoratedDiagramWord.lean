import GluonHardness.ScalarTermCounter

namespace Color.DecoratedDiagramWord
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeScalarMonomials SeparableTreeVertices
open InclusiveScalarMonomials

/-- Each node supplies its outgoing color and Lorentz component. The two node
kinds following the leaf labels have arities two and three. -/
abbrev Letter (n : ℕ) := TreeDiagramCount.Token n × Component

structure Branch (n : ℕ) where
  tree : TreeAmplitudeModel.Tree n
  out : Component
  assignment : Assignment tree

def word {n : ℕ} : (t : TreeAmplitudeModel.Tree n) → Component → Assignment t → List (Letter n)
  | .leaf i,o,_ => [(.inl i,o)]
  | .cubic t u,o,(i,j,s,z) => word t i s ++ word u j z ++ [(.inr false,o)]
  | .quartic t u v,o,(i,j,k,s,z,w) => word t i s ++ word u j z ++ word v k w ++ [(.inr true,o)]

def push {n : ℕ} (stack : List (Branch n)) : Letter n → Option (List (Branch n))
  | (.inl i,o) => some (⟨.leaf i,o,()⟩ :: stack)
  | (.inr false,o) => match stack with
    | u::t::s => some (⟨.cubic t.tree u.tree,o,(t.out,u.out,t.assignment,u.assignment)⟩ :: s)
    | _ => none
  | (.inr true,o) => match stack with
    | v::u::t::s => some (⟨.quartic t.tree u.tree v.tree,o,(t.out,u.out,v.out,t.assignment,u.assignment,v.assignment)⟩ :: s)
    | _ => none

def step {n} (s : Option (List (Branch n))) (x : Letter n) := s.bind (fun l => push l x)

theorem word_stack {n : ℕ} (t : TreeAmplitudeModel.Tree n) (o : Component) (s : Assignment t) (l : List (Branch n)) :
    (word t o s).foldl step (some l)=some (⟨t,o,s⟩ :: l) := by
  induction t generalizing o l with
  | leaf i => cases s; rfl
  | cubic t u ht hu =>
    obtain ⟨i,j,s,z⟩ := s
    simp only [word,List.foldl_append,ht,hu,List.foldl_cons,List.foldl_nil,step,Option.bind_some,push]
  | quartic t u v ht hu hv =>
    obtain ⟨i,j,k,s,z,w⟩ := s
    simp only [word,List.foldl_append,ht,hu,hv,List.foldl_cons,List.foldl_nil,step,Option.bind_some,push]

theorem length_eq {n : ℕ} (t : TreeAmplitudeModel.Tree n) (o : Component) (s : Assignment t) :
    (word t o s).length=(TreeDiagramCount.encode t).length := by
  induction t generalizing o with
  | leaf i => rfl
  | cubic t u ht hu =>
    obtain ⟨i,j,s,z⟩ := s
    simp [word,TreeDiagramCount.encode,ht,hu,Nat.add_assoc]
  | quartic t u v ht hu hv =>
    obtain ⟨i,j,k,s,z,w⟩ := s
    simp [word,TreeDiagramCount.encode,ht,hu,hv,Nat.add_assoc]

def tokens {n} (r : Fin n) (c : Fin n → ColorIndex) (t : Term r) :=
  word t.1.val (c r,t.2.1) t.2.2

theorem tokens_length {n} (r : Fin n) (c : Fin n → ColorIndex) (j : Term r) :
    (tokens r c j).length≤2*n := by
  rw [tokens,length_eq]
  have h : (Finset.univ.erase r).card≤n := by simpa using (Finset.univ.erase r).card_le_univ
  exact (TreeDiagramCount.diagram_encode_length j.1).trans (Nat.mul_le_mul_left 2 h)

theorem tokens_injective {n} (r : Fin n) (c : Fin n → ColorIndex) : Function.Injective (tokens r c) := by
  rintro ⟨⟨t,ht⟩,i,s⟩ ⟨⟨u,hu⟩,j,z⟩ h
  have h' := congrArg (fun l : List (Letter n) => l.foldl step (some [])) h
  change (word t (c r,i) s).foldl step (some [])=(word u (c r,j) z).foldl step (some []) at h'
  rw [word_stack,word_stack] at h'
  cases h'
  rfl

end Color.DecoratedDiagramWord
