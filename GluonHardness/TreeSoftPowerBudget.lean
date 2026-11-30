import GluonHardness.TreeSoftHomogeneity

/-! Combinatorial simultaneous-soft pole budgets for actual tree diagrams.
Channel valuations and numerator estimates are separate analytic obligations. -/
noncomputable section
namespace Color.TreeSoftPowerBudget
open TreeAmplitudeModel TreePartitions

def hardCount {n : ℕ} (H : Finset (Fin n)) : Tree n → ℕ
  | .leaf i => if i ∈ H then 1 else 0
  | .cubic T U => hardCount H T + hardCount H U
  | .quartic T U V => hardCount H T + hardCount H U + hardCount H V

def softCount {n : ℕ} (H : Finset (Fin n)) : Tree n → ℕ
  | .leaf i => if i ∈ H then 0 else 1
  | .cubic T U => softCount H T + softCount H U
  | .quartic T U V => softCount H T + softCount H U + softCount H V

/-- h hard leaves occur inside the rooted diagram; one further hard leg is its
external root. The case k=h is the singleton-hard complementary channel. -/
def denominatorWeight (h k : ℕ) : ℤ :=
  if k = 0 then 2 else if k = 1 ∨ k = h then 1 else 0

def potential (h k : ℕ) : ℤ := if k = 0 then -1 else if k = h then 1 else 0

def currentPoleCost {n : ℕ} (H : Finset (Fin n)) (h : ℕ) : Tree n → ℤ
  | .leaf _ => 0
  | .cubic T U => currentPoleCost H h T + currentPoleCost H h U +
      denominatorWeight h (hardCount H T + hardCount H U) -
      (if hardCount H T + hardCount H U = 0 then 1 else 0)
  | .quartic T U V => currentPoleCost H h T + currentPoleCost H h U + currentPoleCost H h V +
      denominatorWeight h (hardCount H T + hardCount H U + hardCount H V)

def amputatedPoleCost {n : ℕ} (H : Finset (Fin n)) (h : ℕ) : Tree n → ℤ
  | .leaf _ => 0
  | .cubic T U => currentPoleCost H h T + currentPoleCost H h U -
      (if hardCount H T + hardCount H U = 0 then 1 else 0)
  | .quartic T U V => currentPoleCost H h T + currentPoleCost H h U + currentPoleCost H h V

theorem cubic_potential (h a b : ℕ) (hh : 2 ≤ h) (hab : a+b ≤ h) :
    potential h a + potential h b + denominatorWeight h (a+b) -
      (if a+b=0 then 1 else 0) ≤ potential h (a+b) := by
  unfold potential denominatorWeight
  split_ifs <;> omega

theorem quartic_potential (h a b c : ℕ) (hh : 2 ≤ h) (habc : a+b+c ≤ h) :
    potential h a + potential h b + potential h c + denominatorWeight h (a+b+c) ≤
      potential h (a+b+c) := by
  unfold potential denominatorWeight
  split_ifs <;> omega

/-- Every propagated subtree satisfies its hard-count-dependent pole budget. -/
theorem currentPoleCost_bound {n : ℕ} (H : Finset (Fin n)) (h : ℕ) (hh : 2 ≤ h)
    (T : Tree n) (hT : hardCount H T ≤ h) :
    currentPoleCost H h T ≤ (softCount H T : ℤ) + potential h (hardCount H T) := by
  induction T with
  | leaf i =>
    by_cases hi : i ∈ H
    · simp [hardCount,softCount,currentPoleCost,potential,hi,show 1 ≠ h by omega]
    · simp [hardCount,softCount,currentPoleCost,potential,hi]
  | cubic T U hT' hU' =>
    have ht := hT' (by simp only [hardCount] at hT; omega)
    have hu := hU' (by simp only [hardCount] at hT; omega)
    have hp := cubic_potential h (hardCount H T) (hardCount H U) hh hT
    simp only [currentPoleCost,softCount,hardCount,Nat.cast_add]
    omega
  | quartic T U V hT' hU' hV' =>
    have ht := hT' (by simp only [hardCount] at hT; omega)
    have hu := hU' (by simp only [hardCount] at hT; omega)
    have hv := hV' (by simp only [hardCount] at hT; omega)
    have hp := quartic_potential h (hardCount H T) (hardCount H U) (hardCount H V) hh hT
    simp only [currentPoleCost,softCount,hardCount,Nat.cast_add]
    omega

theorem current_amputated_cost {n : ℕ} (H : Finset (Fin n)) (h : ℕ)
    (T : Tree n) (hT : 2 ≤ hardCount H T) :
    currentPoleCost H h T = amputatedPoleCost H h T + denominatorWeight h (hardCount H T) := by
  cases T with
  | leaf i => simp only [hardCount] at hT; split_ifs at hT <;> omega
  | cubic T U => simp only [currentPoleCost,amputatedPoleCost,hardCount]; omega
  | quartic T U V => rfl

/-- The external hard root is amputated: its singleton-hard complementary
propagator is removed, leaving at most one pole unit per soft external leaf. -/
theorem amputatedPoleCost_bound {n : ℕ} (H : Finset (Fin n)) (h : ℕ) (hh : 2 ≤ h)
    (T : Tree n) (hT : hardCount H T = h) :
    amputatedPoleCost H h T ≤ (softCount H T : ℤ) := by
  have hb := currentPoleCost_bound H h hh T (by omega)
  rw [current_amputated_cost H h T (by omega),hT] at hb
  simp only [potential,denominatorWeight,show h ≠ 0 by omega,if_false,if_true,or_true] at hb
  omega

theorem pureSoft_cost_bound {n : ℕ} (H : Finset (Fin n)) (h : ℕ) (hh : 2 ≤ h)
    (T : Tree n) (hT : hardCount H T = 0) :
    currentPoleCost H h T ≤ (softCount H T : ℤ) - 1 := by
  have hb := currentPoleCost_bound H h hh T (by omega)
  have hb' : currentPoleCost H h T + 1 ≤ (softCount H T : ℤ) := by
    simpa [hT,potential] using hb
  omega

theorem singletonHard_cost_bound {n : ℕ} (H : Finset (Fin n)) (h : ℕ) (hh : 2 ≤ h)
    (T : Tree n) (hT : hardCount H T = 1) :
    currentPoleCost H h T ≤ (softCount H T : ℤ) := by
  have hb := currentPoleCost_bound H h hh T (by omega)
  simpa [hT,potential,show 1 ≠ h by omega] using hb

theorem interiorHard_cost_bound {n : ℕ} (H : Finset (Fin n)) (h : ℕ) (hh : 2 ≤ h)
    (T : Tree n) (hpos : 2 ≤ hardCount H T) (hlt : hardCount H T < h) :
    currentPoleCost H h T ≤ (softCount H T : ℤ) := by
  have hb := currentPoleCost_bound H h hh T (by omega)
  simpa [potential,show hardCount H T ≠ 0 by omega,show hardCount H T ≠ h by omega] using hb

theorem complementarySingletonHard_cost_bound {n : ℕ} (H : Finset (Fin n)) (h : ℕ) (hh : 2 ≤ h)
    (T : Tree n) (hT : hardCount H T = h) :
    currentPoleCost H h T ≤ (softCount H T : ℤ) + 1 := by
  have hb := currentPoleCost_bound H h hh T (by omega)
  simpa [hT,potential,show h ≠ 0 by omega] using hb

/-- Count actual nonleaf vertices whose subtree hard count satisfies P. -/
def internalCount {n : ℕ} (H : Finset (Fin n)) (P : ℕ → Prop) [DecidablePred P] : Tree n → ℕ
  | .leaf _ => 0
  | .cubic T U => internalCount H P T + internalCount H P U +
      if P (hardCount H T + hardCount H U) then 1 else 0
  | .quartic T U V => internalCount H P T + internalCount H P U + internalCount H P V +
      if P (hardCount H T + hardCount H U + hardCount H V) then 1 else 0

def pureSoftCubicCount {n : ℕ} (H : Finset (Fin n)) : Tree n → ℕ
  | .leaf _ => 0
  | .cubic T U => pureSoftCubicCount H T + pureSoftCubicCount H U +
      if hardCount H T + hardCount H U = 0 then 1 else 0
  | .quartic T U V => pureSoftCubicCount H T + pureSoftCubicCount H U + pureSoftCubicCount H V

theorem denominatorWeight_count (h k : ℕ) (hh : 2 ≤ h) :
    denominatorWeight h k = 2*(if k=0 then 1 else 0) + (if k=1 ∨ k=h then 1 else 0) := by
  unfold denominatorWeight
  split_ifs <;> omega

/-- The recursive cost is exactly a weighted count of actual propagators and
pure-soft cubic vertices, rather than an independently postulated index. -/
theorem currentPoleCost_count {n : ℕ} (H : Finset (Fin n)) (h : ℕ) (hh : 2 ≤ h) (T : Tree n) :
    currentPoleCost H h T =
      2*(internalCount H (fun k => k=0) T : ℤ) +
      (internalCount H (fun k => k=1 ∨ k=h) T : ℤ) - (pureSoftCubicCount H T : ℤ) := by
  induction T with
  | leaf i => simp [currentPoleCost,internalCount,pureSoftCubicCount]
  | cubic T U hT hU =>
    simp only [currentPoleCost,internalCount,pureSoftCubicCount,Nat.cast_add,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero,hT,hU,denominatorWeight_count h _ hh]
    ring
  | quartic T U V hT hU hV =>
    simp only [currentPoleCost,internalCount,pureSoftCubicCount,Nat.cast_add,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero,hT,hU,hV,denominatorWeight_count h _ hh]
    ring

theorem amputated_count_budget {n : ℕ} (H : Finset (Fin n)) (h : ℕ) (hh : 2 ≤ h)
    (T : Tree n) (hT : hardCount H T = h) :
    2*(internalCount H (fun k => k=0) T : ℤ) +
      (internalCount H (fun k => k=1 ∨ k=h) T : ℤ) -
      (pureSoftCubicCount H T : ℤ) - 1 ≤ (softCount H T : ℤ) := by
  have hb := currentPoleCost_bound H h hh T (by omega)
  rw [currentPoleCost_count H h hh T,hT] at hb
  simp only [potential,show h ≠ 0 by omega,if_false,if_true] at hb
  omega

theorem hardCount_filter {n : ℕ} (H : Finset (Fin n)) (T : Tree n) :
    hardCount H T = (T.leaves.filter (fun i => decide (i ∈ H))).length := by
  induction T with
  | leaf i => by_cases hi : i ∈ H <;> simp [hardCount,Tree.leaves,hi]
  | cubic T U hT hU => simp [hardCount,Tree.leaves,List.filter_append,hT,hU]
  | quartic T U V hT hU hV => simp [hardCount,Tree.leaves,List.filter_append,hT,hU,hV,add_assoc]

theorem softCount_filter {n : ℕ} (H : Finset (Fin n)) (T : Tree n) :
    softCount H T = (T.leaves.filter (fun i => decide (i ∉ H))).length := by
  induction T with
  | leaf i => by_cases hi : i ∈ H <;> simp [softCount,Tree.leaves,hi]
  | cubic T U hT hU => simp [softCount,Tree.leaves,List.filter_append,hT,hU]
  | quartic T U V hT hU hV => simp [softCount,Tree.leaves,List.filter_append,hT,hU,hV,add_assoc]

theorem diagram_hardCount {n : ℕ} (H S : Finset (Fin n)) (T : Diagram S) :
    hardCount H T.val = (S ∩ H).card := by
  have h := (mem_diagrams S T.val).mp T.property
  rw [hardCount_filter]
  have hn := h.2.1.filter (fun i => decide (i ∈ H))
  rw [← List.toFinset_card_of_nodup hn]
  congr 1
  ext i
  simp [← h.2.2]

theorem diagram_softCount {n : ℕ} (H S : Finset (Fin n)) (T : Diagram S) :
    softCount H T.val = (S \ H).card := by
  have h := (mem_diagrams S T.val).mp T.property
  rw [softCount_filter]
  have hn := h.2.1.filter (fun i => decide (i ∉ H))
  rw [← List.toFinset_card_of_nodup hn]
  congr 1
  ext i
  simp [← h.2.2]

/-- The support-indexed form directly applies to every actual diagram. -/
theorem diagram_amputatedPoleCost_bound {n : ℕ} (H S : Finset (Fin n))
    (hh : 2 ≤ (S ∩ H).card) (T : Diagram S) :
    amputatedPoleCost H (S ∩ H).card T.val ≤ ((S \ H).card : ℤ) := by
  have hb := amputatedPoleCost_bound H (S ∩ H).card hh T.val (diagram_hardCount H S T)
  rwa [diagram_softCount H S T] at hb

#print axioms currentPoleCost_bound
#print axioms amputatedPoleCost_bound
#print axioms currentPoleCost_count
#print axioms amputated_count_budget
#print axioms diagram_amputatedPoleCost_bound
end Color.TreeSoftPowerBudget
