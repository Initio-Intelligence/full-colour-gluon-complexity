import GluonHardness.VertexArraySemantics
import GluonHardness.RankArrayProgram
import GluonHardness.TreeGaugeShift
import GluonHardness.TreeCurrentSupport

/-! The rank program on real polarization and color assignments equals the
amputated finite diagram sum, with no propagator at either external boundary. -/
noncomputable section
set_option maxHeartbeats 1600000
namespace Color.PhysicalRankArray
open TreeAmplitudeModel TreeCurrentRecursion TreePartitions TreePartitionRefinement FourGluonSeed
open ColoredTransformTable ColoredRankedConvolution ColoredArrayConvolution OrderedArrayCuts
open SeparableTreeVertices VertexArrayProgram RankArrayProgram
variable {m q : ℕ}

structure Legs (q m : ℕ) where
  p : Fin m → R4
  wave : Fin m → Option (Fin q) → R4
  color : Fin m → Option (Fin q) → ColorIndex

def pol (d : Legs q m) (x : Word q m) := fun i => d.wave i (x i)
def col (d : Legs q m) (x : Word q m) := fun i => d.color i (x i)
def physical (d : Legs q m) (x : Word q m) (S : SetOfLegs m) :=
  summedCurrent d.p (pol d x) (col d x) S

private theorem local_current (d : Legs q m) (x : Word q m) (s : SetOfLegs m) :
    physical d (restrict x s) s = physical d x s := by
  unfold physical summedCurrent
  apply Finset.sum_congr rfl
  intro T _
  have hl : T.val.leaves.toFinset=s := ((mem_diagrams s T.val).mp T.property).2.2
  have eqv (i : Fin m) (hi : i∈T.val.leaves) : restrict x s i=x i := by
    have h : i∈s := hl ▸ List.mem_toFinset.mpr hi
    simp [ColoredRankedConvolution.restrict,h]
  exact (TreeGaugeShift.tree_current_congr _ _ _ _ T.val
    (fun i hi => congrArg (d.wave i) (eqv i hi))).trans
    (TreeCurrentSupport.tree_current_congr_colors _ _ _ _ T.val
      (fun i hi => congrArg (d.color i) (eqv i hi)))

def singletonValue (d : Legs q m) (x : Word q m) (o : Component) : ℝ :=
  if h : (support x).card=1 then
    let i := (support x).min' (Finset.card_pos.mp (by omega))
    if o.1=col d x i then pol d x i o.2 else 0
  else 0

def data (d : Legs q m) : Data ℝ q m where
  weights := VertexArraySemantics.weights q d.p
  half := (2 : ℝ)⁻¹
  sixth := (6 : ℝ)⁻¹
  propagator := tabulate q m fun x =>
    let p := subsetMomentum d.p (support x)
    (dot p p)⁻¹
  singleton := make fun o => tabulate q m fun x => singletonValue d x o

def Valid (d : Legs q m) (J : Bank (Table ℝ q m)) (k : ℕ) : Prop :=
  ∀ x o, read m (get J o) x =
    if 0<(support x).card ∧ (support x).card≤k then coord (physical d x (support x)) o else 0

theorem leaves_valid (d : Legs q m) : Valid d (data d).singleton 1 := by
  intro x o
  simp only [data,get_make,read_tabulate,singletonValue]
  by_cases h : (support x).card=1
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
    simp [h,hi,physical,TreeWardInduction.summedCurrent_singleton,coord]
    split_ifs <;> rfl
  · rw [dif_neg h,if_neg (by omega)]

private theorem zero_word {d : Legs q m} {J : Bank (Table ℝ q m)} {k : ℕ}
    (h : Valid d J k) (o : Component) : NonemptyTable (get J o) := by
  simpa [NonemptyTable,support] using h (fun _ => none) o

private theorem restricted {d : Legs q m} {J : Bank (Table ℝ q m)} {k : ℕ}
    (h : Valid d J k) (x : Word q m) {S : SetOfLegs m} (hs : S ⊆ support x)
    (hp : S.Nonempty) (hk : S.card≤k) :
    VertexArraySemantics.current (get J) x S = physical d x S := by
  funext a μ
  change read m (get J (a,μ)) (restrict x S) = _
  rw [h,support_restriction x hs,if_pos ⟨Finset.card_pos.mpr hp,hk⟩,local_current]
  rfl

private theorem cuts {s : SetOfLegs m} (P : OrderedBinaryPartition s) :
    P.val.1 ⊆ s ∧ P.val.2 ⊆ s ∧ P.val.1.card<s.card ∧ P.val.2.card<s.card := by
  have h := Finset.card_union_of_disjoint P.property.2.2.1
  rw [P.property.2.2.2] at h
  have := Finset.card_pos.mpr P.property.1
  have := Finset.card_pos.mpr P.property.2.1
  exact ⟨Finset.subset_union_left.trans (le_of_eq P.property.2.2.2),
    Finset.subset_union_right.trans (le_of_eq P.property.2.2.2),by omega,by omega⟩

private theorem full_restriction (x : Word q m) : restrict x (support x) = x := by
  funext i
  by_cases hi : x i=none <;> simp [restrict,support,hi]

theorem numerator_exact {d : Legs q m} {J : Bank (Table ℝ q m)} {k : ℕ} (h : Valid d J k)
    (x : Word q m) (o : Component) (hk : (support x).card≤k+1) (hl : 2≤(support x).card) :
    read m (numerator (data d) J o).result x =
      coord (amputatedCurrent d.p (pol d x) (col d x) (support x)) o := by
  let S := support x
  have b := VertexArraySemantics.cubic_array d.p (get J) (zero_word h) x (s := S) (by rfl) o
  have t := VertexArraySemantics.quartic_array d.p (get J) (zero_word h) x (s := S) (by rfl) o
  simp only [projected,S,full_restriction] at b t
  have p := congrArg (fun z => coord z o)
    (OrderedTreeConvolution.physical_recursion d.p (pol d x) (col d x) hl)
  simp only [numerator,read_point,constant,input,read_tabulate,data,b,t]
  rw [p]
  simp only [coord,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  apply congrArg₂ (·+·)
  · apply congrArg ((2 : ℝ)⁻¹ * ·)
    apply Finset.sum_congr rfl
    intro P _
    have hc := cuts P
    rw [OrderedTreeConvolution.binary,restricted h x hc.1 P.property.1 (by omega),
      restricted h x hc.2.1 P.property.2.1 (by omega)]
    rfl
  · apply congrArg ((6 : ℝ)⁻¹ * ·)
    apply Finset.sum_congr rfl
    intro P _
    apply Finset.sum_congr rfl
    intro Q _
    have hc := cuts P
    have hd := cuts Q
    rw [restricted h x (hd.1.trans hc.1) Q.property.1 (by omega),
      restricted h x (hd.2.1.trans hc.1) Q.property.2.1 (by omega),
      restricted h x hc.2.1 P.property.2.1 (by omega)]
    rfl

theorem iteration_valid (d : Legs q m) (t : ℕ) :
    Valid d (iterate (data d) t).result (t+1) := by
  induction t with
  | zero => exact leaves_valid d
  | succ t ih =>
    intro x o
    rw [iterate,get_result]
    simp only [update, read_tabulate]
    by_cases he : (support x).card=t+2
    · rw [if_pos he, if_pos (by omega),read_point]
      change read m (data d).propagator x * _ = _
      rw [numerator_exact ih x o (by omega) (by omega)]
      simp only [data, read_tabulate,physical,summedCurrent_eq _ _ _ (show 2≤(support x).card by omega),
        coord,Pi.smul_apply,smul_eq_mul]
    · rw [if_neg he,ih]
      have heq : (support x).card≤t.succ+1 ↔ (support x).card≤t+1 := by omega
      simp only [heq]

theorem root_exact (d : Legs q m) (x : Word q m) (o : Component)
    (h : 2≤(support x).card) :
    read m (get (amputate (data d) ((support x).card-2)).result o) x =
      coord (amputatedCurrent d.p (pol d x) (col d x) (support x)) o := by
  unfold amputate
  rw [get_result]
  exact numerator_exact (iteration_valid d _) x o (by omega) h

end Color.PhysicalRankArray
