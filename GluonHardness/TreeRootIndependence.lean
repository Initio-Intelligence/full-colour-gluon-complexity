import GluonHardness.TreeRerooting
import GluonHardness.TreeCurrentPairing

/-! Root transport of actual tree contractions. -/
noncomputable section
namespace Color.TreeRootIndependence
open TreeAmplitudeModel TreePartitions TreeRerooting TreeCurrentPairing FourGluonSeed
open scoped BigOperators

theorem attachTwo_amputated {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (t u : Tree n) : (attachTwo t u).amputated p ε c = (Tree.cubic t u).amputated p ε c := by
  unfold attachTwo
  split_ifs
  · rfl
  · exact joinTwo_swap _ _ _ _

theorem attachThree_amputated {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (t u v : Tree n) :
    (attachThree t u v).amputated p ε c = (Tree.quartic t u v).amputated p ε c := by
  unfold attachThree
  split_ifs <;> simp only [Tree.amputated, joinThree_swap_first, joinThree_swap_last]

/-- A cut edge carries exactly one internal propagator. An external leaf carries none. -/
def edgeValue {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex) (a b : Tree n) : ℝ :=
  match b with
  | .leaf _ => pairCurrent (a.amputated p ε c) (b.current p ε c)
  | .cubic _ _ => pairCurrent (a.current p ε c) (b.amputated p ε c)
  | .quartic _ _ _ => pairCurrent (a.current p ε c) (b.amputated p ε c)

theorem complementary_square (P Q : R4) (h : P+Q=0) : dot P P = dot Q Q := by
  have he : P = -Q := eq_neg_of_add_eq_zero_left h
  rw [he]
  simp [dot]

theorem edgeValue_symm {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (a b : Tree n) (h : a.momentum p + b.momentum p = 0) :
    edgeValue p ε c a b = edgeValue p ε c b a := by
  have hsq := complementary_square (a.momentum p) (b.momentum p) h
  cases a <;> cases b
  all_goals simp only [Tree.momentum] at hsq
  all_goals simp only [edgeValue, Tree.current, Tree.amputated,
    pairCurrent_smul_left]
  all_goals first | exact pairCurrent_comm _ _ | rw [hsq, pairCurrent_comm]

theorem edgeValue_attach {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (a b : Tree n) (f : Frame n) :
    edgeValue p ε c a (f.attach b) = pairCurrent (a.current p ε c) ((f.attach b).amputated p ε c) := by
  cases f <;> simp only [Frame.attach, attachTwo, attachThree] <;> split_ifs <;> rfl

theorem frame_momentum_swap {n : ℕ} (p : Fin n → R4) (a b : Tree n) (f : Frame n) :
    a.momentum p + (f.attach b).momentum p = (f.attach a).momentum p + b.momentum p := by
  cases f <;> simp only [Frame.attach, attachTwo_momentum, attachThree_momentum] <;> abel

theorem edgeValue_frame {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (a b : Tree n) (f : Frame n) (h : a.momentum p + (f.attach b).momentum p = 0) :
    edgeValue p ε c a (f.attach b) = edgeValue p ε c (f.attach a) b := by
  have h' : (f.attach a).momentum p + b.momentum p = 0 := by
    rw [← frame_momentum_swap p a b f]; exact h
  rw [edgeValue_symm p ε c (f.attach a) b h', edgeValue_attach, edgeValue_attach]
  cases f with
  | one u =>
    simp only [Frame.attach]
    rw [attachTwo_amputated, attachTwo_amputated]
    simp only [Tree.amputated]
    have hp : a.momentum p = -(b.momentum p + u.momentum p) := by
      apply eq_neg_of_add_eq_zero_left
      simpa only [Frame.attach, attachTwo_momentum] using h
    rw [pair_joinTwo_root_swap, ← hp]
  | two u v =>
    simp only [Frame.attach]
    rw [attachThree_amputated, attachThree_amputated]
    simp only [Tree.amputated]
    exact pair_joinThree_root_swap _ _ _ _

def frameMomentum {n : ℕ} (p : Fin n → R4) : Frame n → R4
  | .one u => u.momentum p
  | .two u v => u.momentum p + v.momentum p

theorem frame_attach_momentum {n : ℕ} (p : Fin n → R4) (t : Tree n) (f : Frame n) :
    (f.attach t).momentum p = t.momentum p + frameMomentum p f := by
  cases f <;> simp [Frame.attach, attachTwo_momentum, attachThree_momentum, frameMomentum, add_assoc]

theorem plug_momentum {n : ℕ} (p : Fin n → R4) (t : Tree n) (fs : List (Frame n)) :
    (plug t fs).momentum p = t.momentum p + (fs.map (frameMomentum p)).sum := by
  induction fs generalizing t with
  | nil => simp [plug]
  | cons f fs ih => simp [plug, ih, frame_attach_momentum, add_assoc]

theorem edgeValue_plug_reverse {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (a b : Tree n) (fs : List (Frame n))
    (h : a.momentum p + (plug b fs).momentum p = 0) :
    edgeValue p ε c a (plug b fs) = edgeValue p ε c (plug a fs.reverse) b := by
  induction fs using List.reverseRecOn generalizing a with
  | nil => rfl
  | append_singleton fs f ih =>
    have h' : a.momentum p + (f.attach (plug b fs)).momentum p = 0 := by
      simpa [plug_append, plug] using h
    have hnew : (f.attach a).momentum p + (plug b fs).momentum p = 0 := by
      rw [← frame_momentum_swap p a (plug b fs) f]
      exact h'
    rw [plug_append]
    change edgeValue p ε c a (f.attach (plug b fs)) = _
    rw [edgeValue_frame p ε c a (plug b fs) f h', ih (f.attach a) hnew]
    simp [plug]

theorem pair_leaf_left {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (i : Fin n) (A : Current) :
    pairCurrent ((Tree.leaf i).current p ε c) A = dot (ε i) (A (c i)) :=
  pairCurrent_basis_left (c i) (ε i) A

theorem edgeValue_leaf_left {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (i : Fin n) (t : Tree n) :
    edgeValue p ε c (.leaf i) t = dot (ε i) (t.amputated p ε c (c i)) := by
  cases t <;> exact pair_leaf_left p ε c i _

theorem edgeValue_leaf_right {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (i : Fin n) (t : Tree n) :
    edgeValue p ε c t (.leaf i) = dot (ε i) (t.amputated p ε c (c i)) := by
  change pairCurrent (t.amputated p ε c) ((Tree.leaf i).current p ε c) = _
  rw [pairCurrent_comm, pair_leaf_left]

theorem tree_root_independent {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (i j : Fin n) (t : Tree n) (hc : t.Canonical) (hj : j ∈ t.leaves)
    (h : p i + t.momentum p = 0) :
    dot (ε i) (t.amputated p ε c (c i)) =
      dot (ε j) ((reroot i j t).amputated p ε c (c j)) := by
  have hp := edgeValue_plug_reverse p ε c (.leaf i) (.leaf j) (spine j t)
    (by simpa only [Tree.momentum, plug_spine j t hc hj] using h)
  rw [plug_spine j t hc hj, edgeValue_leaf_left, edgeValue_leaf_right] at hp
  exact hp

/-- The same canonical tree amplitude supported on an arbitrary ambient leaf subset. -/
def supportedAmplitude {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (S : Finset (Fin n)) (root : Fin n) : ℂ :=
  -(Complex.I ^ (S.card-3)) *
    (dot (ε root) (amputatedCurrent p ε c (S.erase root) (c root)) : ℂ)

theorem contracted_amputated_sum {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (S : Finset (Fin n)) (i : Fin n) :
    dot (ε i) (amputatedCurrent p ε c S (c i)) =
      ∑ t : Diagram S, dot (ε i) (t.val.amputated p ε c (c i)) := by
  have hs : amputatedCurrent p ε c S = ∑ t : Diagram S, t.val.amputated p ε c := by
    exact (Finset.sum_coe_sort (diagrams S) (fun t => t.amputated p ε c)).symm
  rw [hs, Finset.sum_apply, dot_sum_right]

theorem supported_amplitude_root_independent {n : ℕ} (p ε : Fin n → R4)
    (c : Fin n → ColorIndex) (S : Finset (Fin n)) (i j : Fin n)
    (hi : i ∈ S) (hj : j ∈ S) (hcons : (∑ k ∈ S, p k) = 0) :
    supportedAmplitude p ε c S i = supportedAmplitude p ε c S j := by
  by_cases hij : i = j
  · subst j; rfl
  have hs : dot (ε i) (amputatedCurrent p ε c (S.erase i) (c i)) =
      dot (ε j) (amputatedCurrent p ε c (S.erase j) (c j)) := by
    rw [contracted_amputated_sum, contracted_amputated_sum]
    let e := supportedRerootEquiv S i j hi hj hij
    calc
      _ = ∑ t : Diagram (S.erase i), dot (ε j) ((e t).val.amputated p ε c (c j)) := by
        apply Finset.sum_congr rfl
        intro t _
        have ht := (mem_diagrams _ _).mp t.property
        have hjt : j ∈ t.val.leaves := by
          rw [← List.mem_toFinset, ht.2.2]
          simp [hj, Ne.symm hij]
        have hm : p i + t.val.momentum p = 0 := by
          rw [diagram_momentum]
          change p i + (∑ k ∈ S.erase i, p k) = 0
          rw [Finset.add_sum_erase S p hi]
          exact hcons
        exact tree_root_independent p ε c i j t ht.1 hjt hm
      _ = _ := e.sum_comp (fun t : Diagram (S.erase j) =>
        dot (ε j) (t.val.amputated p ε c (c j)))
  simp only [supportedAmplitude, hs]

theorem amplitude_root_independent {n : ℕ} (p ε : Fin n → R4)
    (c : Fin n → ColorIndex) (i j : Fin n) (hcons : (∑ k, p k) = 0) :
    amplitude p ε c i = amplitude p ε c j := by
  simpa only [supportedAmplitude, Finset.card_univ, Fintype.card_fin, amplitude] using
    supported_amplitude_root_independent p ε c Finset.univ i j
      (Finset.mem_univ i) (Finset.mem_univ j) hcons

#print axioms edgeValue_plug_reverse
#print axioms tree_root_independent
#print axioms supported_amplitude_root_independent
#print axioms amplitude_root_independent
end Color.TreeRootIndependence
