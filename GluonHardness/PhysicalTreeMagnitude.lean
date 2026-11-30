import GluonHardness.RationalTemporalProjector
import GluonHardness.TreeVertexBounds
import GluonHardness.TreeDiagramCount
import GluonHardness.TreeInclusiveObservable

/-! Direct bounds for the literal rational-input tree diagrams, amplitudes
and the inclusive physical polarization sum. -/
noncomputable section
namespace Color.PhysicalTreeMagnitude
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeVertexBounds RationalPolarizationFrame
open scoped BigOperators
abbrev Mom := RationalMomentumHeight.Q4

private def size {n : ℕ} (t : Tree n) := t.cubicCount+t.quarticCount

private theorem tree_estimate {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    {P D F : ℝ} (hp : 1≤P) (hd : 1≤D) (hf : 1≤F)
    (hc : D*(2048*P)≤F) (hq : D*98304≤F)
    (hm : ∀ t : Tree n,t.leaves.Nodup → VectorBound (t.momentum p) P)
    (hinv : ∀ t : Tree n,t.leaves.Nodup → |(dot (t.momentum p) (t.momentum p))⁻¹|≤D)
    (he : ∀ i, VectorBound (ε i) 1) (t : Tree n) (ht : t.leaves.Nodup) :
    CurrentBound (t.current p ε c) (F^size t) ∧ CurrentBound (t.amputated p ε c) (F^size t) := by
  have atten (s : Tree n) (u : ℝ) (X : Current) (hX : CurrentBound X u) (hu : 0≤u)
      (hreg : s.leaves.Nodup) :
      CurrentBound ((dot (s.momentum p) (s.momentum p))⁻¹ • X) (D*u) ∧ CurrentBound X (D*u) := by
    refine ⟨?_,fun a μ => (hX a μ).trans (le_mul_of_one_le_left hu hd)⟩
    intro a μ
    change |(dot (s.momentum p) (s.momentum p))⁻¹ * X a μ| ≤ _
    rw [abs_mul]; exact mul_le_mul (hinv s hreg) (hX a μ) (abs_nonneg _) (by linarith)
  have F0 := le_trans (by norm_num : (0:ℝ)≤1) hf
  induction t with
  | leaf i =>
    suffices h : CurrentBound (fun a => if a=c i then ε i else 0) 1 by simpa [Tree.current,Tree.amputated,size,Tree.cubicCount,Tree.quarticCount] using And.intro h h
    intro a μ; by_cases ha : a=c i
    · simpa [ha] using he i μ
    · simp [ha]
  | cubic t u ih ju =>
    obtain ⟨ht',hu',_⟩ := List.nodup_append'.mp ht
    have J := joinTwo_bound (by linarith : 0≤P) (pow_nonneg F0 (size t)) (pow_nonneg F0 (size u))
      (hm t ht') (hm u hu') (ih ht').1 (ju hu').1
    have hs := atten (.cubic t u) _ _ J (by positivity) ht
    have limit : D*(2048*P*F^size t*F^size u) ≤ F^size (.cubic t u) := by
      have heq : size (.cubic t u)=1+(size t+size u) := by simp [size,Tree.cubicCount,Tree.quarticCount]; omega
      rw [heq,pow_add,pow_add,pow_one]
      calc _ = (D*(2048*P))*(F^size t*F^size u) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
    exact ⟨fun a μ => (hs.1 a μ).trans limit,fun a μ => (hs.2 a μ).trans limit⟩
  | quartic t u v it iu iv =>
    obtain ⟨htu,hv,_⟩ := List.nodup_append'.mp ht
    obtain ⟨ht',hu',_⟩ := List.nodup_append'.mp htu
    have J := joinThree_bound (pow_nonneg F0 (size t)) (pow_nonneg F0 (size u)) (pow_nonneg F0 (size v))
      (it ht').1 (iu hu').1 (iv hv).1
    have hs := atten (.quartic t u v) _ _ J (by positivity) ht
    have limit : D*(98304*F^size t*F^size u*F^size v) ≤ F^size (.quartic t u v) := by
      have heq : size (.quartic t u v)=1+(size t+size u+size v) := by simp [size,Tree.cubicCount,Tree.quarticCount]; omega
      rw [heq,pow_add,pow_add,pow_add,pow_one]
      calc _ = (D*98304)*(F^size t*F^size u*F^size v) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right hq (by positivity)
    exact ⟨fun a μ => (hs.1 a μ).trans limit,fun a μ => (hs.2 a μ).trans limit⟩

def vertexBits (n L : ℕ) := 17+n+L+8*n*L

set_option maxHeartbeats 1000000 in
theorem diagram_bound {n L : ℕ} (p : Fin n → Mom) (hp : ∀ j, RationalMomentumHeight.Height L (p j))
    (ε : Fin n → R4) (he : ∀ j, VectorBound (ε j) 1) (c : Fin n → ColorIndex)
    (S : Finset (Fin n)) (t : Tree n) (ht : t∈diagrams S) :
    CurrentBound (t.current (fun i => liftQ (p i)) ε c) (2^(vertexBits n L * n)) ∧
    CurrentBound (t.amputated (fun i => liftQ (p i)) ε c) (2^(vertexBits n L * n)) := by
  let v := fun i => liftQ (p i)
  obtain ⟨_,_,_,hs⟩ := RationalMomentumHeight.subset_bounds p hp
  have hcast (u : Tree n) (hu : u.leaves.Nodup) :
      u.momentum v = liftQ (∑ i ∈ u.leaves.toFinset,p i) := by
    rw [tree_momentum_sum,←List.sum_toFinset _ hu]
    funext μ
    simp [v,liftQ,Finset.sum_apply]
  have P (u : Tree n) (hu : u.leaves.Nodup) : VectorBound (u.momentum v) (2^(n+L)) := by
    rw [hcast u hu]
    intro μ
    apply le_trans (b := (n:ℝ)*2^L)
    · exact_mod_cast (hs u.leaves.toFinset).1 μ
    · rw [pow_add]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le) (by positivity)
  have D (u : Tree n) (hu : u.leaves.Nodup) :
      |(dot (u.momentum v) (u.momentum v))⁻¹| ≤ (2:ℝ)^(8*n*L) := by
    rw [hcast u hu,dot_cast]
    let x := ∑ j ∈ u.leaves.toFinset, p j
    by_cases hx : RationalMomentumHeight.dot x x=0
    · change |((RationalMomentumHeight.dot x x : ℚ):ℝ)⁻¹| ≤ _
      rw [hx]; simp
    · have hh := (hs u.leaves.toFinset).2 hx
      have hpos : 0 < |RationalMomentumHeight.dot x x| := abs_pos.mpr hx
      have hq : |(RationalMomentumHeight.dot x x)⁻¹|≤(2:ℚ)^(8*n*L) := by
        rw [abs_inv,inv_eq_one_div]
        apply (div_le_iff₀ hpos).mpr
        exact (div_le_iff₀' (by positivity : (0:ℚ)<2^(8*n*L))).mp hh
      exact_mod_cast hq
  have ha := (mem_diagrams _ _).mp ht
  have fsz : (2:ℝ)^vertexBits n L = 2^(8*n*L)*(131072*2^(n+L)) := by
    simp only [vertexBits,pow_add]; norm_num; ring
  have hf : (1:ℝ)≤2^vertexBits n L := one_le_pow₀ (by norm_num)
  have A := tree_estimate v ε c (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=n+L))
    (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=8*n*L)) hf
    (by rw [fsz]; gcongr <;> norm_num) (by rw [fsz]; gcongr; nlinarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=n+L)])
    P D he t ha.2.1
  have hsz : size t ≤ n := by
    have hc := (List.toFinset_card_of_nodup ha.2.1).symm.trans (congrArg Finset.card ha.2.2)
    have hn : S.card≤n := by simpa using S.card_le_univ
    have hv := t.leaves_length_eq_vertices
    unfold size; omega
  have hm : ((2:ℝ)^vertexBits n L)^size t ≤ 2^(vertexBits n L * n) := by
    rw [pow_mul]; exact pow_le_pow_right₀ hf hsz
  exact ⟨fun a μ => (A.1 a μ).trans hm,fun a μ => (A.2 a μ).trans hm⟩


def currentBits (n L : ℕ) := 2*n*(n+2) + vertexBits n L*n

theorem current_bound {n L : ℕ} (p : Fin n → Mom) (hp : ∀ j, RationalMomentumHeight.Height L (p j))
    (ε : Fin n → R4) (he : ∀ j, VectorBound (ε j) 1) (c : Fin n → ColorIndex) (S : Finset (Fin n)) :
    CurrentBound (amputatedCurrent (fun i => liftQ (p i)) ε c S) (2^currentBits n L) := by
  intro a μ
  unfold amputatedCurrent
  rw [Finset.sum_apply,Finset.sum_apply]
  calc
    _ ≤ ∑ t ∈ diagrams S, |t.amputated (fun i => liftQ (p i)) ε c a μ| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ diagrams S, (2:ℝ)^(vertexBits n L*n) :=
      Finset.sum_le_sum (fun t ht => (diagram_bound p hp ε he c S t ht).2 a μ)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,currentBits,pow_add]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h := TreeDiagramCount.diagram_count_dyadic S
      rw [Fintype.card_coe] at h
      exact_mod_cast h

theorem amplitude_bound {n L : ℕ} (p : Fin n → Mom) (hp : ∀ j, RationalMomentumHeight.Height L (p j))
    (ε : Fin n → R4) (he : ∀ j, VectorBound (ε j) 1) (c : Fin n → ColorIndex) (root : Fin n) :
    ‖amplitude (fun i => liftQ (p i)) ε c root‖ ≤ 2^(2+currentBits n L) := by
  have h := dot_bound (by norm_num : (0:ℝ)≤1) (he root)
    (current_bound p hp ε he c (Finset.univ.erase root) (c root))
  norm_num [amplitude,norm_mul,pow_add] at h ⊢
  exact h

def inclusiveBits (n L : ℕ) := 4*n+2*(2+currentBits n L)

/-- All physical polarization and color assignments at once; the frame is
the explicit rational orthonormal frame at every legal external momentum. -/
theorem inclusive_bound {n L : ℕ} (p : Fin n → Mom) (hp : ∀ j, RationalMomentumHeight.Height L (p j))
    (hn : ∀ i, RationalMomentumHeight.dot (p i) (p i)=0) (hne : ∀ i, p i≠0) (root : Fin n) :
    TreeInclusiveObservable.squaredNorm (fun i => liftQ (p i))
      (fun i a => liftQ (frame (p i) a)) root ≤ 2^(inclusiveBits n L) := by
  let E := 2+currentBits n L
  have hb (h : Fin n → Fin 2) (c : Fin n → ColorIndex) :
      Complex.normSq (amplitude (fun i => liftQ (p i)) (fun i => liftQ (frame (p i) (h i))) c root)
        ≤ ((2:ℝ)^E)^2 := by
    rw [Complex.normSq_eq_norm_sq]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    apply amplitude_bound p hp
    intro i μ
    exact_mod_cast frame_bounded (hn i) (hne i) (h i) μ
  unfold TreeInclusiveObservable.squaredNorm
  calc
    _ ≤ ∑ _h : Fin n → Fin 2, ∑ _c : Fin n → ColorIndex, ((2:ℝ)^E)^2 :=
      Finset.sum_le_sum (fun h _ => Finset.sum_le_sum (fun c _ => hb h c))
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
        ColorIndex,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      change (2:ℝ)^n * (8^n * (2^E)^2) = 2^(4*n+2*E)
      rw [pow_add (2:ℝ) (4*n) (2*E),pow_mul (2:ℝ) 4 n,show 2*E=E*2 by omega, pow_mul (2:ℝ) E 2]
      have hh : (2:ℝ)^4=2*8 := by norm_num
      rw [hh,mul_pow]; ring

theorem inclusiveBits_le (n L : ℕ) :
    inclusiveBits n L ≤ 64*(n+1)^2*(L+1) := by
  unfold inclusiveBits currentBits vertexBits
  nlinarith [Nat.zero_le (n^2*L),Nat.zero_le (n*L),Nat.zero_le (n^2)]

#print axioms diagram_bound
#print axioms inclusive_bound

end Color.PhysicalTreeMagnitude
