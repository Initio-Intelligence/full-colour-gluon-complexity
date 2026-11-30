import GluonHardness.TreeDiagramCount

namespace Color.DiagramCounter
open TreeAmplitudeModel TreeDiagramCount TreePartitions

def token {n : ℕ} : Token n → ℕ
  | .inl i => i.val+1
  | .inr false => n+1
  | .inr true => n+2

def readToken (n d : ℕ) : Option (Token n) :=
  if h : 0<d ∧ d≤n then some (.inl ⟨d-1,by omega⟩)
  else if d=n+1 then some (.inr false) else if d=n+2 then some (.inr true) else none

theorem token_lt {n : ℕ} (i : Token n) : token i<n+3 := by
  rcases i with i | b
  · simp only [token]; omega
  · cases b <;> simp [token]

theorem read_token {n : ℕ} (i : Token n) : readToken n (token i)=some i := by
  rcases i with i | b
  · simp [readToken,token,show i.val+1≤n by omega]
  · cases b <;> simp [readToken,token]

def pack {n : ℕ} : List (Token n) → ℕ
  | [] => 0
  | i::w => token i+(n+3)*pack w

def unpack (n : ℕ) : ℕ → ℕ → List (Token n)
  | 0,_ => []
  | k+1,x => match readToken n (x%(n+3)) with
    | none => []
    | some i => i::unpack n k (x/(n+3))

theorem pack_lt {n : ℕ} (w : List (Token n)) : pack w<(n+3)^w.length := by
  induction w with
  | nil => simp [pack]
  | cons i w ih =>
    simp only [pack,List.length_cons,pow_succ]
    have h := Nat.mul_le_mul_left (n+3) (show pack w+1≤(n+3)^w.length by omega)
    have := token_lt i
    nlinarith

theorem unpack_pack {n : ℕ} (w : List (Token n)) (k : ℕ) (hk : w.length≤k) :
    unpack n k (pack w)=w := by
  induction w generalizing k with
  | nil => cases k <;> simp [pack,unpack,readToken]
  | cons i w ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have hi := token_lt i
      simp only [pack,unpack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,read_token,
        Nat.add_mul_div_left _ _ (by omega : 0<n+3),Nat.div_eq_of_lt hi,zero_add]
      rw [ih k (by simpa using hk)]

def code {n : ℕ} (t : Tree n) := pack (encode t)

def ordered {n : ℕ} : Tree n → Bool
  | .leaf _ => true
  | .cubic t u => ordered t && ordered u && decide (t.minimum<u.minimum)
  | .quartic t u v => ordered t && ordered u && ordered v && decide (t.minimum<u.minimum) && decide (u.minimum<v.minimum)

@[simp] theorem ordered_iff {n : ℕ} (t : Tree n) : ordered t=true ↔ t.Canonical := by
  induction t <;> simp_all [ordered,Tree.Canonical,and_assoc]

/-- Checking the tree, the canonical child order, leaves, and then the original code
rejects every spurious or repeated representation without building a list of diagrams. -/
def decode {n : ℕ} (S : Finset (Fin n)) (x : ℕ) : Option (Tree n) := do
  let (t,rest) ← parse (S.card+1) (unpack n (2*S.card) x)
  if rest=[] ∧ ordered t=true ∧ t.leaves.Nodup ∧ t.leaves.toFinset=S ∧ code t=x then some t else none

theorem decodes {n : ℕ} (S : Finset (Fin n)) (t : Diagram S) : decode S (code t.val)=some t.val := by
  have ht := (mem_diagrams _ _).mp t.property
  have hc : t.val.leaves.length=S.card :=
    (List.toFinset_card_of_nodup ht.2.1).symm.trans (congrArg Finset.card ht.2.2)
  have hp := parse_encode_append t.val (S.card+1) (by have := t.val.height_lt_leaves; omega) []
  rw [List.append_nil] at hp
  simp only [decode,code,unpack_pack _ _ (diagram_encode_length t),hp,Option.bind_some]
  simp [ht.1,ht.2.1,ht.2.2,code]

theorem valid {n : ℕ} (S : Finset (Fin n)) (x : ℕ) (t : Tree n) :
    decode S x=some t ↔ t∈diagrams S ∧ code t=x := by
  constructor
  · unfold decode
    cases h : parse (S.card+1) (unpack n (2*S.card) x) with
    | none => simp
    | some z =>
      obtain ⟨u,rest⟩ := z
      change (if rest=[] ∧ ordered u=true ∧ u.leaves.Nodup ∧ u.leaves.toFinset=S ∧ code u=x then some u else none)=some t → _
      split
      · rename_i hh; intro hh'; cases hh'
        exact ⟨(mem_diagrams _ _).mpr ⟨(ordered_iff _).mp hh.2.1,hh.2.2.1,hh.2.2.2.1⟩,hh.2.2.2.2⟩
      · simp
  · rintro ⟨ht,rfl⟩; exact decodes S ⟨t,ht⟩

theorem code_bound {n : ℕ} (S : Finset (Fin n)) (t : Diagram S) : code t.val<(n+3)^(2*S.card) :=
  (pack_lt (encode t.val)).trans_le (Nat.pow_le_pow_right (by omega) (diagram_encode_length t))

end Color.DiagramCounter
