import GluonHardness.InclusiveScalarMonomials
import GluonHardness.PhysicalRankMagnitudes

noncomputable section
namespace Color.ScalarMonomialMagnitude
open TreeScalarMonomials InclusiveScalarMonomials TreeAmplitudeModel TreePartitions TreeVertexBounds
open FourGluonSeed SeparableTreeVertices PhysicalTreeMagnitude RationalPolarizationFrame

def vertices {n : ℕ} (t : Tree n) := t.cubicCount+t.quarticCount

theorem vertex_bound {n L} (p : Fin n → Mom) (hp : ∀ i,RationalMomentumHeight.Height L (p i))
    (ε : Fin n → R4) (he : ∀ i,VectorBound (ε i) 1) (c : Fin n → ColorIndex) (t : Tree n)
    (ht : t.leaves.Nodup) (a : Bool) (o : Component) (s : Assignment t) :
    |weight (fun i => liftQ (p i)) ε c t a o s|≤((2:ℝ)^vertexBits n L)^vertices t := by
  let P := fun i => liftQ (p i)
  let F := (2:ℝ)^vertexBits n L
  have hP (z : Tree n) (hz : z.leaves.Nodup) : z.momentum P=subsetMomentum P z.leaves.toFinset := by
    rw [tree_momentum_sum,←List.sum_toFinset P hz]; rfl
  have hprop (z : Tree n) (hz : z.leaves.Nodup) (b : Bool) : |propFactor P z b|≤(2:ℝ)^(8*n*L) := by
    cases b
    · simpa only [propFactor,Bool.false_eq_true,ite_false,hP z hz] using (PhysicalRankMagnitudes.input_bounds p hp z.leaves.toFinset).2
    · simpa [propFactor] using (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=8*n*L))
  have hmul : (2:ℝ)^(8*n*L)*(2:ℝ)^(17+n+L)=F := by simp [F,vertexBits,←pow_add]; ring_nf
  have hcol (z : Tree n) (hz : z.leaves.Nodup) (o i j k : Component) :=
    PhysicalRankMagnitudes.coefficient_bounds p hp z.leaves.toFinset o i j k
  change |weight P ε c t a o s|≤F^vertices t
  induction t generalizing a o with
  | leaf i =>
    by_cases h : o.1=c i <;> simp [weight,vertices,Tree.cubicCount,Tree.quarticCount,h,he i o.2]
  | cubic t u ht' hu' =>
    obtain ⟨htc,huc,_⟩ := List.nodup_append'.mp ht
    obtain ⟨i,j,s,k⟩ := s
    have l := (hcol t htc o i j j).1
    have r := (hcol u huc o i j j).2.1
    have coeff : |leftWeight o i j (t.momentum P)+rightWeight o i j (u.momentum P)|≤(2:ℝ)^(17+n+L) := by
      rw [hP t htc,hP u huc]; apply (abs_add_le _ _).trans
      have h := add_le_add l r
      calc _ ≤ _ := h
           _ = (2:ℝ)^(12+n+L) := by simp [pow_add]; ring
           _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have kbound := mul_le_mul (hprop _ ht a) coeff (abs_nonneg _) (by positivity)
    rw [hmul] at kbound
    have hsize : vertices (.cubic t u)=1+(vertices t+vertices u) := by simp [vertices,Tree.cubicCount,Tree.quarticCount]; omega
    simp only [weight,abs_mul,hsize,pow_add,pow_one]
    exact mul_le_mul kbound (mul_le_mul (ht' htc false i s) (hu' huc false j k) (abs_nonneg _) (by positivity))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
  | quartic t u v ht' hu' hv' =>
    obtain ⟨htu,hvc,_⟩ := List.nodup_append'.mp ht
    obtain ⟨htc,huc,_⟩ := List.nodup_append'.mp htu
    obtain ⟨i,j,k,s,z,w⟩ := s
    have coeff := (hcol t htc o i j k).2.2
    have hx : |contact o i j k|≤(2:ℝ)^(17+n+L) := coeff.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have kbound := mul_le_mul (hprop _ ht a) hx (abs_nonneg _) (by positivity)
    rw [hmul] at kbound
    have hsize : vertices (.quartic t u v)=1+(vertices t+vertices u+vertices v) := by
      simp [vertices,Tree.cubicCount,Tree.quarticCount]; omega
    simp only [weight,abs_mul,hsize,pow_add,pow_one]
    apply mul_le_mul kbound _ (by positivity) (by positivity)
    apply mul_le_mul _ (hv' hvc false k w) (abs_nonneg _) (by positivity)
    exact mul_le_mul (ht' htc false i s) (hu' huc false j z) (abs_nonneg _) (by positivity)

theorem term_bound {n L} (p : Fin n → Mom) (hp : ∀ i,RationalMomentumHeight.Height L (p i))
    (ε : Fin n → R4) (he : ∀ i,VectorBound (ε i) 1) (c : Fin n → ColorIndex) (r : Fin n) (s : Term r) :
    |term (fun i => liftQ (p i)) ε c r s|≤(2:ℝ)^(vertexBits n L*n) := by
  have hd := (mem_diagrams _ _).mp s.1.property
  have hv := s.1.val.leaves_length_eq_vertices
  have hc := (List.toFinset_card_of_nodup hd.2.1).symm.trans (congrArg Finset.card hd.2.2)
  have hn : (Finset.univ.erase r).card≤n := by simpa using (Finset.univ.erase r).card_le_univ
  have hsz : vertices s.1.val≤n := by unfold vertices; omega
  have hw := vertex_bound p hp ε he c s.1.val hd.2.1 true (c r,s.2.1) s.2.2
  have hr : |signedWave (ε r) s.2.1|≤1 := by unfold signedWave; split <;> simpa using he r s.2.1
  unfold term; rw [abs_mul,pow_mul]
  apply (mul_le_mul hr hw (abs_nonneg _) (by norm_num)).trans
  rw [one_mul]; exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ)≤2)) hsz

theorem contribution_bound {n L} (p : Fin n → Mom) (hp : ∀ i,RationalMomentumHeight.Height L (p i))
    (E : Fin n → Fin 2 → R4) (he : ∀ i h,VectorBound (E i h) 1) (r : Fin n) (j : Index r) :
    |contribution (fun i => liftQ (p i)) E r j|≤(2:ℝ)^(2*(vertexBits n L*n)) := by
  unfold contribution
  rw [abs_mul,two_mul,pow_add]
  exact mul_le_mul (term_bound p hp _ (fun i => he i _) _ r _) (term_bound p hp _ (fun i => he i _) _ r _)
    (abs_nonneg _) (by positivity)

end Color.ScalarMonomialMagnitude
