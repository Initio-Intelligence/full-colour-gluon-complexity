import GluonHardness.CoalitionVertexGadget
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin

/-! Four-rim wheel candidate for exact color symmetrization. This module proves
only the local maximum signature; global interpolation/planarity is separate. -/
namespace CountingColorMixerLocal
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def next (i : Fin 4) : Fin 4 := ⟨(i.val+1)%4,by omega⟩
def alternating (b : Fin 4 → Bool) : Prop :=
  b=![true,false,true,false] ∨ b=![false,true,false,true]
def boolScore (b : Fin 4 → Bool) : Int :=
  (∑i,if b i then 1 else 0)-3*(∑i,if b i && b (next i) then 1 else 0)

theorem bool_certificate : ∀b : Fin 4 → Bool,boolScore b≤2 ∧ (boolScore b=2 → alternating b) := by
  unfold alternating
  decide +kernel

def eqWeight {α : Type*} [DecidableEq α] (a b : α) : Int := if a=b then 1 else 0
def score {α : Type*} [DecidableEq α] (a : α) (r : Fin 4 → α) : Int :=
  (∑i,eqWeight a (r i))-3*(∑i,eqWeight (r i) (r (next i)))
def bits {α : Type*} [DecidableEq α] (a : α) (r : Fin 4 → α) : Fin 4 → Bool :=
  fun i=>decide (a=r i)

theorem score_le_bool {α : Type*} [DecidableEq α] (a : α) (r : Fin 4 → α) :
    score a r≤boolScore (bits a r) := by
  have hn : (∑i,if bits a r i && bits a r (next i) then (1 : Int) else 0)≤
      ∑i,eqWeight (r i) (r (next i)) := by
    apply Finset.sum_le_sum
    intro i hi
    change (if (bits a r i && bits a r (next i))=true then (1 : Int) else 0)≤
      (if r i=r (next i) then 1 else 0)
    split_ifs with h k k
    · norm_num
    · exfalso
      apply k
      simp only [Bool.and_eq_true,bits,decide_eq_true_eq] at h
      exact h.1.symm.trans h.2
    · norm_num
    · norm_num
  have hp : (∑i,eqWeight a (r i))=∑i,if bits a r i then (1 : Int) else 0 := by simp [eqWeight,bits]
  unfold score boolScore
  rw [hp]
  omega

theorem score_bound {α : Type*} [DecidableEq α] (a : α) (r : Fin 4 → α) : score a r≤2 :=
  (score_le_bool a r).trans (bool_certificate _).1

theorem score_max_iff {α : Type*} [DecidableEq α] (a b d x y : α) :
    score a ![b,d,x,y]=2 ↔
      (a=b ∧ a≠d ∧ a=x ∧ a≠y) ∨ (a≠b ∧ a=d ∧ a≠x ∧ a=y) := by
  constructor
  · intro hs
    have hb := score_le_bool a ![b,d,x,y]
    have hc := (bool_certificate (bits a ![b,d,x,y])).1
    have he : boolScore (bits a ![b,d,x,y])=2 := by omega
    rcases (bool_certificate _).2 he with he|he
    · left
      have h0 := congrFun he 0
      have h1 := congrFun he 1
      have h2 := congrFun he 2
      have h3 := congrFun he 3
      change decide (a=b)=true at h0
      change decide (a=d)=false at h1
      change decide (a=x)=true at h2
      change decide (a=y)=false at h3
      exact ⟨of_decide_eq_true h0,of_decide_eq_false h1,of_decide_eq_true h2,of_decide_eq_false h3⟩
    · right
      have h0 := congrFun he 0
      have h1 := congrFun he 1
      have h2 := congrFun he 2
      have h3 := congrFun he 3
      change decide (a=b)=false at h0
      change decide (a=d)=true at h1
      change decide (a=x)=false at h2
      change decide (a=y)=true at h3
      exact ⟨of_decide_eq_false h0,of_decide_eq_true h1,of_decide_eq_false h2,of_decide_eq_true h3⟩
  · rintro (⟨rfl,hd,rfl,hy⟩|⟨hb,rfl,hx,rfl⟩)
    · simp only [score,Fin.sum_univ_succ]
      simp [eqWeight,next,hd,hy,Ne.symm hd,Ne.symm hy]
    · simp only [score,Fin.sum_univ_succ]
      simp [eqWeight,next,hb,hx,Ne.symm hb,Ne.symm hx]

noncomputable def firstCount (q : Nat) (a b c d : Fin q) : Nat :=
  Fintype.card {xy : Fin q × Fin q // a=c ∧ score a ![b,d,xy.1,xy.2]=2}

 theorem firstCount_eq (q : Nat) (a b c d : Fin q) :
    firstCount q a b c d=if a=c ∧ ((a=b ∧ c≠d) ∨ (a≠b ∧ c=d)) then q-1 else 0 := by
  classical
  unfold firstCount
  rw [Fintype.card_subtype]
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_prod_type,score_max_iff]
  by_cases hac : a=c
  · subst c
    by_cases hab : a=b
    · subst b
      by_cases had : a=d
      · simp [had]
      · simp only [had,not_false_eq_true,eq_self_iff_true,not_true_eq_false,true_and,false_and,or_false,ite_true]
        try simp only [ite_and]
        simp [Finset.sum_ite_irrel,Finset.sum_ite,had,Finset.filter_and,Finset.filter_ne,Finset.filter_const,apply_ite (fun z : Finset (Fin q)=>(z∩Finset.univ.erase a).card),apply_ite Finset.card]
    · by_cases had : a=d
      · subst d
        simp only [hab,not_false_eq_true,eq_self_iff_true,not_true_eq_false,false_and,true_and,false_or,ite_true]
        try simp only [ite_and]
        simp [Finset.sum_ite_irrel,Finset.sum_ite,hab,Finset.filter_and,Finset.filter_ne,Finset.filter_const,apply_ite (fun z : Finset (Fin q)=>(z∩Finset.univ.erase a).card),apply_ite Finset.card]
      · simp [hab,had]
  · simp [hac]

noncomputable def secondCount (q : Nat) (a b c d : Fin q) : Nat := firstCount q b a d c
noncomputable def doubleCount (q : Nat) (a b c d : Fin q) : Nat :=
  ∑xy : Fin q × Fin q,firstCount q a b xy.1 xy.2*secondCount q xy.1 xy.2 c d

def transition {q : Nat} (a b c d : Fin q) : Nat :=
  if (a=b ∧ c=d ∧ a≠c) ∨ (a≠b ∧ d=a ∧ c≠d) then 1 else 0

theorem doubleCount_eq (q : Nat) (a b c d : Fin q) :
    doubleCount q a b c d=(q-1)^2*transition a b c d := by
  classical
  unfold doubleCount
  rw [Finset.sum_eq_single (a,d)]
  · unfold secondCount transition
    rw [firstCount_eq,firstCount_eq]
    by_cases hab : a=b <;> by_cases had : a=d <;> by_cases hcd : c=d <;>
      simp_all [pow_two,eq_comm]
  · intro xy hxy hn
    by_cases hxa : xy.1=a
    · have hyd : xy.2≠d := by intro hy; exact hn (Prod.ext hxa hy)
      simp [secondCount,firstCount_eq,hyd]
    · have hax : a≠xy.1 := Ne.symm hxa
      simp [firstCount_eq,hax]
  · simp

#print axioms doubleCount_eq
#print axioms score_max_iff
#print axioms firstCount_eq
end CountingColorMixerLocal
