import GluonHardness.TreePartitions

/-! A short injective prefix encoding bounds the actual finite tree-diagram family. -/
noncomputable section
namespace Color.TreeDiagramCount
open TreeAmplitudeModel TreePartitions

abbrev Token (n : ℕ) := Fin n ⊕ Bool

def encode {n : ℕ} : Tree n → List (Token n)
  | .leaf i => [Sum.inl i]
  | .cubic t u => Sum.inr false :: (encode t ++ encode u)
  | .quartic t u v => Sum.inr true :: (encode t ++ encode u ++ encode v)

def parse {n : ℕ} : ℕ → List (Token n) → Option (Tree n × List (Token n))
  | 0,_ => none
  | _+1,[] => none
  | _+1,Sum.inl i::xs => some (.leaf i,xs)
  | k+1,Sum.inr false::xs => do
      let (t,ys) ← parse k xs
      let (u,zs) ← parse k ys
      pure (.cubic t u,zs)
  | k+1,Sum.inr true::xs => do
      let (t,ys) ← parse k xs
      let (u,zs) ← parse k ys
      let (v,ws) ← parse k zs
      pure (.quartic t u v,ws)

theorem parse_encode_append {n : ℕ} (t : Tree n) (k : ℕ) (hk : t.height < k)
    (xs : List (Token n)) : parse k (encode t ++ xs) = some (t,xs) := by
  induction t generalizing k xs with
  | leaf i => cases k <;> simp_all [parse, encode]
  | cubic t u iht ihu =>
    change max t.height u.height + 1 < k at hk
    cases k with
    | zero => omega
    | succ k =>
      have ht : t.height < k := by omega
      have hu : u.height < k := by omega
      simp [encode, parse, List.append_assoc, iht k ht, ihu k hu]
  | quartic t u v iht ihu ihv =>
    change max (max t.height u.height) v.height + 1 < k at hk
    cases k with
    | zero => omega
    | succ k =>
      have ht : t.height < k := by omega
      have hu : u.height < k := by omega
      have hv : v.height < k := by omega
      simp [encode, parse, List.append_assoc, iht k ht, ihu k hu, ihv k hv]

theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro t u he
  let k := max t.height u.height + 1
  have ht : t.height < k := by dsimp [k]; omega
  have hu : u.height < k := by dsimp [k]; omega
  have hp := congrArg (parse k) he
  have h1 := parse_encode_append t k ht []
  have h2 := parse_encode_append u k hu []
  simp only [List.append_nil] at h1 h2
  rw [h1,h2] at hp
  exact (Prod.mk.inj (Option.some.inj hp)).1

theorem encode_length {n : ℕ} (t : Tree n) : (encode t).length+1 ≤ 2*t.leaves.length := by
  induction t with
  | leaf i => simp [encode,Tree.leaves]
  | cubic t u iht ihu => simp only [encode,Tree.leaves,List.length_cons,List.length_append] at *; omega
  | quartic t u v iht ihu ihv => simp only [encode,Tree.leaves,List.length_cons,List.length_append] at *; omega

def diagramCode {n : ℕ} {S : Finset (Fin n)} (t : Diagram S) :
    Fin (2*S.card) → Option (Token n) := fun i => (encode t.val)[i.val]?

theorem diagram_encode_length {n : ℕ} {S : Finset (Fin n)} (t : Diagram S) :
    (encode t.val).length ≤ 2*S.card := by
  have ht := (mem_diagrams _ _).mp t.property
  have hc : t.val.leaves.length = S.card := by
    exact (List.toFinset_card_of_nodup ht.2.1).symm.trans (congrArg Finset.card ht.2.2)
  have he := encode_length t.val
  omega

theorem diagramCode_injective {n : ℕ} (S : Finset (Fin n)) :
    Function.Injective (@diagramCode n S) := by
  intro t u he
  apply Subtype.ext
  apply encode_injective
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 2*S.card
  · exact congrFun he ⟨i,hi⟩
  · have ht := diagram_encode_length t
    have hu := diagram_encode_length u
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem diagram_count_bound {n : ℕ} (S : Finset (Fin n)) :
    Fintype.card (Diagram S) ≤ (n+3)^(2*S.card) := by
  have hc := Fintype.card_le_of_injective _ (diagramCode_injective S)
  simpa [Token, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc

theorem diagram_count_dyadic {n : ℕ} (S : Finset (Fin n)) :
    Fintype.card (Diagram S) ≤ 2^(2*n*(n+2)) := by
  have hb : n+3 ≤ 2^(n+2) := Nat.lt_two_pow_self
  have hs : S.card ≤ n := by simpa using Finset.card_le_univ S
  calc
    _ ≤ (n+3)^(2*S.card) := diagram_count_bound S
    _ ≤ (2^(n+2))^(2*S.card) := Nat.pow_le_pow_left hb _
    _ = 2^((n+2)*(2*S.card)) := (pow_mul _ _ _).symm
    _ ≤ 2^(2*n*(n+2)) := Nat.pow_le_pow_right (by omega) (by nlinarith)

#print axioms parse_encode_append
#print axioms encode_injective
#print axioms diagramCode_injective
#print axioms diagram_count_bound
#print axioms diagram_count_dyadic
end Color.TreeDiagramCount
