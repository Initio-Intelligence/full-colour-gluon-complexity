import GluonHardness.CountingColorMixerStrip
import GluonHardness.CountingColorMixerTransfer

/-! Actual color fibers of the frozen raw NOT-strip vertices. The input pair
uses the reverse orientation of the distinguished input dart: vertices0,1 of
the first block. Each new block shares exactly its vertices0,1 with the old
ordered output, and introduces precisely its six remaining vertices. -/
noncomputable section
namespace CountingColorMixerStripCounting
open CountingColorMixerStrip CountingColorMixerLocal
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
abbrev Pair (q : Nat) := Fin q×Fin q

def blockScore {q : Nat} (c : Fin 8→Fin q) : Int :=
  score (c 0) ![c 1,c 2,c 3,c 4]+score (c 2) ![c 0,c 5,c 6,c 7]
def blockInput {q : Nat} (c : Fin 8→Fin q) : Pair q := (c 0,c 1)
def blockOutput {q : Nat} (c : Fin 8→Fin q) : Pair q := (c 5,c 2)

theorem block_bound {q : Nat} (c : Fin 8→Fin q) : blockScore c≤4 := by
  have h1 := score_bound (c 0) ![c 1,c 2,c 3,c 4]
  have h2 := score_bound (c 2) ![c 0,c 5,c 6,c 7]
  unfold blockScore
  omega

theorem block_max_iff {q : Nat} (c : Fin 8→Fin q) : blockScore c=4 ↔
    score (c 0) ![c 1,c 2,c 3,c 4]=2 ∧ score (c 2) ![c 0,c 5,c 6,c 7]=2 := by
  have h1 := score_bound (c 0) ![c 1,c 2,c 3,c 4]
  have h2 := score_bound (c 2) ![c 0,c 5,c 6,c 7]
  unfold blockScore
  omega

abbrev BlockFiber {q : Nat} (l r : Pair q) :=
  {c : Fin 8→Fin q // blockInput c=l ∧ blockOutput c=r ∧ blockScore c=4}
abbrev BlockPieces {q : Nat} (l r : Pair q) :=
  {xy : Pair q // score l.1 ![l.2,r.2,xy.1,xy.2]=2}×
  {zw : Pair q // score r.2 ![l.1,r.1,zw.1,zw.2]=2}

def blockPieceColors {q : Nat} (l r : Pair q) (z : BlockPieces l r) : Fin 8→Fin q :=
  ![l.1,l.2,r.2,z.1.1.1,z.1.1.2,r.1,z.2.1.1,z.2.1.2]

def blockEquiv {q : Nat} (l r : Pair q) : BlockFiber l r≃BlockPieces l r where
  toFun c := by
    have hl1 := congrArg Prod.fst c.2.1
    have hl2 := congrArg Prod.snd c.2.1
    have hr1 := congrArg Prod.fst c.2.2.1
    have hr2 := congrArg Prod.snd c.2.2.1
    have hs := (block_max_iff c.1).mp c.2.2.2
    change c.1 0=l.1 at hl1
    change c.1 1=l.2 at hl2
    change c.1 5=r.1 at hr1
    change c.1 2=r.2 at hr2
    exact ⟨⟨(c.1 3,c.1 4),by simpa only [hl1,hl2,hr1,hr2] using hs.1⟩,
      ⟨(c.1 6,c.1 7),by simpa only [hl1,hl2,hr1,hr2] using hs.2⟩⟩
  invFun z := ⟨blockPieceColors l r z,by
    refine ⟨rfl,rfl,(block_max_iff _).mpr ?_⟩
    exact ⟨z.1.2,z.2.2⟩⟩
  left_inv := by
    intro c
    apply Subtype.ext
    have h0 := (congrArg Prod.fst c.2.1).symm
    have h1 := (congrArg Prod.snd c.2.1).symm
    have h5 := (congrArg Prod.fst c.2.2.1).symm
    have h2 := (congrArg Prod.snd c.2.2.1).symm
    funext i
    fin_cases i <;> first | rfl | exact h0 | exact h1 | exact h2 | exact h5
  right_inv := by rintro ⟨⟨⟨a,b⟩,h1⟩,⟨⟨c,d⟩,h2⟩⟩; rfl

theorem doubleCount_middle {q : Nat} (l r : Pair q) :
    doubleCount q l.1 l.2 r.1 r.2=
      firstCount q l.1 l.2 l.1 r.2*secondCount q l.1 r.2 r.1 r.2 := by
  classical
  unfold doubleCount
  rw [Finset.sum_eq_single (l.1,r.2)]
  · intro u hu hne
    by_cases h1 : u.1=l.1
    · have h2 : u.2≠r.2 := by intro h; exact hne (Prod.ext h1 h)
      simp [secondCount,firstCount_eq,h2]
    · simp [firstCount_eq,Ne.symm h1]
  · simp

theorem block_card {q : Nat} (l r : Pair q) :
    Fintype.card (BlockFiber l r)=doubleCount q l.1 l.2 r.1 r.2 := by
  classical
  rw [Fintype.card_congr (blockEquiv l r),doubleCount_middle]
  simp [BlockPieces,firstCount,secondCount]

def inputPair {q : Nat} (n : Nat) (c : RawVertex n→Fin q) : Pair q :=
  (c (label n (flip n (input n))),c (label n (input n)))
def outputPair {q : Nat} (n : Nat) (c : RawVertex n→Fin q) : Pair q :=
  (c (label n (output n)),c (label n (flip n (output n))))
def blockColors {q : Nat} (n : Nat) (c : RawVertex (n+1)→Fin q) : Fin 8→Fin q :=
  fun i=>c (addedLabel (label n (output n)) (label n (flip n (output n))) i)
def joinColors {q : Nat} (n : Nat) (c : RawVertex n→Fin q) (b : Fin 8→Fin q) : RawVertex (n+1)→Fin q :=
  Sum.elim c (fun i=>b i.succ.succ)

theorem inputPair_zero {q : Nat} (c : RawVertex 0→Fin q) : inputPair 0 c=blockInput c := rfl
theorem outputPair_zero {q : Nat} (c : RawVertex 0→Fin q) : outputPair 0 c=blockOutput c := rfl
theorem inputPair_succ {q : Nat} (n : Nat) (c : RawVertex (n+1)→Fin q) :
    inputPair (n+1) c=inputPair n (fun v=>c (.inl v)) := rfl
theorem outputPair_succ {q : Nat} (n : Nat) (c : RawVertex (n+1)→Fin q) :
    outputPair (n+1) c=blockOutput (blockColors n c) := rfl
theorem blockColors_input {q : Nat} (n : Nat) (c : RawVertex (n+1)→Fin q) :
    blockInput (blockColors n c)=outputPair n (fun v=>c (.inl v)) := rfl

theorem blockColors_join {q : Nat} (n : Nat) (c : RawVertex n→Fin q) (b : Fin 8→Fin q)
    (hb : blockInput b=outputPair n c) : blockColors n (joinColors n c b)=b := by
  have h0 := congrArg Prod.fst hb
  have h1 := congrArg Prod.snd hb
  funext i
  refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun j=>?_) i) i
  · exact h0.symm
  · exact h1.symm
  · rfl

theorem join_decompose {q : Nat} (n : Nat) (c : RawVertex (n+1)→Fin q) :
    joinColors n (fun v=>c (.inl v)) (blockColors n c)=c := by
  funext v
  cases v <;> rfl

def rawScore {q : Nat} : (n : Nat)→(RawVertex n→Fin q)→Int
  | 0,c=>blockScore c
  | n+1,c=>rawScore n (fun v=>c (.inl v))+blockScore (blockColors n c)

theorem rawScore_bound {q : Nat} (n : Nat) (c : RawVertex n→Fin q) : rawScore n c≤4*((n : Int)+1) := by
  induction n with
  | zero => exact block_bound c
  | succ n ih =>
    have h1 := ih (fun v=>c (.inl v))
    have h2 := block_bound (blockColors n c)
    simp only [rawScore,Int.natCast_add,Int.natCast_one]
    omega

theorem rawScore_succ_max {q : Nat} (n : Nat) (c : RawVertex (n+1)→Fin q) :
    rawScore (n+1) c=4*(((n+1 : Nat) : Int)+1) ↔
      rawScore n (fun v=>c (.inl v))=4*((n : Int)+1) ∧ blockScore (blockColors n c)=4 := by
  have h1 := rawScore_bound n (fun v=>c (.inl v))
  have h2 := block_bound (blockColors n c)
  simp only [rawScore,Int.natCast_add,Int.natCast_one]
  omega

abbrev Fiber {q : Nat} (n : Nat) (l r : Pair q) :=
  {c : RawVertex n→Fin q // inputPair n c=l ∧ outputPair n c=r ∧ rawScore n c=4*((n : Int)+1)}

def stepEquiv {q : Nat} (n : Nat) (l r : Pair q) :
    Fiber (n+1) l r≃Σm : Pair q,Fiber n l m×BlockFiber m r where
  toFun c := ⟨outputPair n (fun v=>c.1 (.inl v)),
    ⟨fun v=>c.1 (.inl v),⟨c.2.1,rfl,((rawScore_succ_max n c.1).mp c.2.2.2).1⟩⟩,
    ⟨blockColors n c.1,⟨rfl,c.2.2.1,((rawScore_succ_max n c.1).mp c.2.2.2).2⟩⟩⟩
  invFun z := ⟨joinColors n z.2.1.1 z.2.2.1,by
    have hb : blockInput z.2.2.1=outputPair n z.2.1.1 := z.2.2.2.1.trans z.2.1.2.2.1.symm
    refine ⟨z.2.1.2.1,?_,(rawScore_succ_max n _).mpr ?_⟩
    · rw [outputPair_succ,blockColors_join n _ _ hb]
      exact z.2.2.2.2.1
    · rw [blockColors_join n _ _ hb]
      exact ⟨z.2.1.2.2.2,z.2.2.2.2.2⟩⟩
  left_inv := by intro c; apply Subtype.ext; exact join_decompose n c.1
  right_inv := by
    rintro ⟨m,⟨c,hc⟩,⟨b,hb⟩⟩
    dsimp only
    have hm : outputPair n c=m := hc.2.1
    subst m
    have he := blockColors_join n c b hb.1
    apply Sigma.ext (by rfl)
    apply heq_of_eq
    apply Prod.ext
    · apply Subtype.ext; rfl
    · apply Subtype.ext; exact he

def count {q : Nat} (n : Nat) (l r : Pair q) : Nat := Fintype.card (Fiber n l r)

theorem count_zero {q : Nat} (l r : Pair q) : count 0 l r=doubleCount q l.1 l.2 r.1 r.2 :=
  block_card l r

theorem count_succ {q : Nat} (n : Nat) (l r : Pair q) :
    count (n+1) l r=∑m : Pair q,count n l m*doubleCount q m.1 m.2 r.1 r.2 := by
  unfold count
  rw [Fintype.card_congr (stepEquiv n l r)]
  simp only [Fintype.card_sigma,Fintype.card_prod,block_card]

#print axioms block_card
#print axioms stepEquiv
#print axioms count_succ
end CountingColorMixerStripCounting
