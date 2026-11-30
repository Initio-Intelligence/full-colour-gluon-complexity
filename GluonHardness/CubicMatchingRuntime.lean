import GluonHardness.CubicBipartiteEdgeColors

namespace RegularMultigraphMatching.Runtime
open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.MaxFlow
variable {l r m : ℕ}

-- A scan builds a materialized set. Its callback must include the cost of each test.
def collect {α β : Type} [DecidableEq β] (label : α → β) (test : α → TimeM ℕ Bool) :
    List α → TimeM ℕ (Finset β)
  | [] => pure ∅
  | k::ks => do
    let keep ← test k
    let rest ← collect label test ks
    return ← (⟨if keep then insert (label k) rest else rest,1⟩ : TimeM ℕ (Finset β))

theorem member {α β : Type} [DecidableEq β] (label : α → β) (test : α → TimeM ℕ Bool)
    (xs : List α) (b : β) :
    b∈(collect label test xs).ret ↔ ∃ k∈xs,(test k).ret=true ∧ label k=b := by
  induction xs with
  | nil => simp [collect]
  | cons k xs ih =>
    cases h : (test k).ret <;> simp only [collect,TimeM.ret_bind,h,Bool.false_eq_true,Bool.true_eq,if_false,if_true,Finset.mem_insert,ih,List.mem_cons] <;> grind

theorem cost {α β : Type} [DecidableEq β] (label : α → β) (test : α → TimeM ℕ Bool)
    (xs : List α) (U : ℕ) (h : ∀ k,(test k).time≤U) :
    (collect label test xs).time≤xs.length*(U+1) := by
  induction xs with
  | nil => simp [collect]
  | cons k xs ih =>
    simp only [collect,TimeM.time_bind,TimeM.time_pure,Nat.add_zero,List.length_cons,Nat.add_one_mul]
    have := h k; omega

def table (S : Edges m) (e : Ends l r m) := collect e (fun k => ⟨decide (k∈S),1⟩) (List.finRange m)
def support (T : Finset (Fin l × Fin r)) (p : Fin l × Fin r) := decide (p∈T)

theorem table_correct (S : Edges m) (e : Ends l r m) : support (table S e).ret=graph S e := by
  funext p; simp [table,support,graph,member]

def earlier (S : Edges m) (e : Ends l r m) (k : Fin m) :=
  collect id (fun j => ⟨decide (j∈S ∧ e j=e k ∧ j<k),3⟩) (List.finRange m)

def pick (S : Edges m) (e : Ends l r m) (M : Finset (Fin l × Fin r)) (k : Fin m) :
    TimeM ℕ Bool := do
  let before ← earlier S e k
  (⟨decide (k∈S ∧ e k∈M ∧ before=∅),3⟩ : TimeM ℕ Bool)

theorem pick_correct (S : Edges m) (e : Ends l r m) (M : Finset (Fin l × Fin r)) (k : Fin m) :
    (pick S e M k).ret=true ↔ k∈S ∧ e k∈M ∧ ∀ j∈S,e j=e k → k≤j := by
  simp only [pick,TimeM.ret_bind,decide_eq_true_eq,Finset.eq_empty_iff_forall_notMem]
  simp [earlier,member]

def pass (S : Edges m) (e : Ends l r m) : TimeM ℕ (Edges m) := do
  let T ← table S e
  let M ← bipartiteMatchingM (support T)
  collect id (pick S e M.matching) (List.finRange m)

theorem pass_correct (S : Edges m) (e : Ends l r m) : (pass S e).ret=chosen S e := by
  ext k; simp [pass,member,table_correct,pick_correct,chosen,maximum]; symm; apply Finset.mem_filter

def bound (l r m : ℕ) :=
  let N := 2+(l+r)
  m*2+(N*N*(N/2)+4)*(N*N+5*N)+m*(m*4+4)

theorem pass_time (S : Edges m) (e : Ends l r m) : (pass S e).time≤bound l r m := by
  have ht : (table S e).time≤m*2 := by
    simpa [table] using cost e (fun k => (⟨decide (k∈S),1⟩ : TimeM ℕ Bool)) (List.finRange m) 1 (fun _ => le_rfl)
  have hp (M : Finset (Fin l×Fin r)) (k : Fin m) : (pick S e M k).time≤m*4+3 := by
    have he := cost id (fun j => (⟨decide (j∈S ∧ e j=e k ∧ j<k),3⟩ : TimeM ℕ Bool)) (List.finRange m) 3 (fun _ => le_rfl)
    simpa [pick,earlier] using Nat.add_le_add_right he 3
  have hc (M : Finset (Fin l×Fin r)) := cost id (pick S e M) (List.finRange m) (m*4+3) (hp M)
  have hf := bipartiteMatchingM_time_le (support (table S e).ret)
  simp only [List.length_finRange] at hc
  simp only [pass,TimeM.time_bind,bound]
  have := hc (bipartiteMatchingM (support (table S e).ret)).ret.matching
  dsimp only at hf; norm_num only [Nat.add_assoc,Nat.reduceAdd] at this; omega

def colorTable (S : Edges m) (e : Ends l r m) : TimeM ℕ (Edges m × Edges m) := do
  let A ← pass S e
  let R ← collect id (fun k => ⟨decide (k∈S ∧ k∉A),2⟩) (List.finRange m)
  let B ← pass R e
  pure (A,B)

def readColor (T : Edges m × Edges m) (k : Fin m) : Fin 3 := if k∈T.1 then 0 else if k∈T.2 then 1 else 2

theorem correct (S : Edges m) (e : Ends l r m) : readColor (colorTable S e).ret=color S e := by
  have hd (A : Edges m) : (collect id (fun k => ⟨decide (k∈S ∧ k∉A),2⟩) (List.finRange m)).ret=S\A := by
    ext k; simp [member]
  simp only [colorTable,TimeM.ret_bind,TimeM.ret_pure,pass_correct,hd]; rfl

theorem time (S : Edges m) (e : Ends l r m) : (colorTable S e).time≤2*bound l r m+3*m := by
  let A := (pass S e).ret
  let R := collect id (fun k => (⟨decide (k∈S ∧ k∉A),2⟩ : TimeM ℕ Bool)) (List.finRange m)
  have hh : R.time≤m*3 := by
    simpa [R] using cost id (fun k => (⟨decide (k∈S ∧ k∉A),2⟩ : TimeM ℕ Bool)) (List.finRange m) 2 (fun _ => le_rfl)
  have ha := pass_time S e
  have hb := pass_time R.ret e
  change (pass S e).time+(R.time+((pass R.ret e).time+0))≤_
  omega

end RegularMultigraphMatching.Runtime
