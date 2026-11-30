import GluonHardness.JointSoftRegularization

/-! Compatibility of a joint limit with existing inner limits.
No continuity on nearby boundary faces is assumed. -/
noncomputable section
namespace JointIteratedLimit
open Filter Topology

theorem tendsto_inner_limits {X Y Z : Type*} [PseudoMetricSpace Z]
    {lx : Filter X} {ly : Filter Y} [NeBot ly]
    (F : X → Y → Z) (G : X → Z) (L : Z)
    (hF : Tendsto (fun p : X × Y => F p.1 p.2) (lx ×ˢ ly) (𝓝 L))
    (hG : ∀ᶠ x in lx, Tendsto (F x) ly (𝓝 (G x))) : Tendsto G lx (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hnear := Metric.tendsto_nhds.mp hF (ε/2) (by linarith)
  obtain ⟨s,hs,t,ht,hst⟩ := Filter.mem_prod_iff.mp hnear
  filter_upwards [hs,hG] with x hx hxlim
  have hd : Tendsto (fun y => dist (F x y) L) ly (𝓝 (dist (G x) L)) :=
    hxlim.dist tendsto_const_nhds
  have hbound : ∀ᶠ y in ly, dist (F x y) L ≤ ε/2 := by
    filter_upwards [ht] with y hy
    exact le_of_lt (hst (show (x,y) ∈ s ×ˢ t from ⟨hx,hy⟩))
  exact (le_of_tendsto hd hbound).trans_lt (by linarith)

theorem iterated_value_unique {X Y Z : Type*} [MetricSpace Z]
    {lx : Filter X} {ly : Filter Y} [NeBot lx] [NeBot ly]
    (F : X → Y → Z) (G : X → Z) (L M : Z)
    (hF : Tendsto (fun p : X × Y => F p.1 p.2) (lx ×ˢ ly) (𝓝 L))
    (hG : ∀ᶠ x in lx, Tendsto (F x) ly (𝓝 (G x)))
    (hM : Tendsto G lx (𝓝 M)) : L = M :=
  tendsto_nhds_unique (tendsto_inner_limits F G L hF hG) hM

open Color.JointSoftRegularization

theorem punctured_pi (m : ℕ) :
    punctured m = Filter.pi (fun _ : Fin m => 𝓝[≠] (0 : ℝ)) := by
  have he : offAxes m = Set.pi Set.univ (fun _ : Fin m => ({0} : Set ℝ)ᶜ) := by
    ext t
    simp [offAxes,Set.mem_pi]
  rw [punctured,he,nhdsWithin_pi_univ_eq]
  rfl

instance punctured_neBot (m : ℕ) : NeBot (punctured m) := by
  rw [punctured_pi]
  infer_instance

theorem snoc_tendsto (m : ℕ) :
    Tendsto (fun p : Parameter m × ℝ => Fin.snoc p.1 p.2)
      (punctured m ×ˢ 𝓝[≠] (0 : ℝ)) (punctured (m+1)) := by
  have hc : Continuous (fun p : Parameter m × ℝ => (Fin.snoc p.1 p.2 : Parameter (m+1))) := by
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using (continuous_snd : Continuous (fun p : Parameter m × ℝ => p.2))
    · simpa [Function.comp_def] using (continuous_apply j).comp (continuous_fst : Continuous (fun p : Parameter m × ℝ => p.1))
  have hz : (Fin.snoc (0 : Parameter m) (0 : ℝ) : Parameter (m+1)) = 0 := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  have hle : (punctured m ×ˢ 𝓝[≠] (0 : ℝ)) ≤ 𝓝 ((0 : Parameter m), (0 : ℝ)) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa [hz] using (hc.tendsto ((0 : Parameter m),(0 : ℝ))).mono_left hle
  · have hm : offAxes m ×ˢ ({0} : Set ℝ)ᶜ ∈ (punctured m ×ˢ 𝓝[≠] (0 : ℝ)) :=
      Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin
    filter_upwards [hm] with p hp
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hp.2
    · simpa using hp.1 j

theorem remove_last_limit {m : ℕ} {Z : Type*} [PseudoMetricSpace Z]
    (F : Parameter (m+1) → Z) (G : Parameter m → Z) (L : Z)
    (hF : Tendsto F (punctured (m+1)) (𝓝 L))
    (hG : ∀ᶠ x in punctured m, Tendsto (fun y : ℝ => F (Fin.snoc x y))
      (𝓝[≠] (0 : ℝ)) (𝓝 (G x))) : Tendsto G (punctured m) (𝓝 L) :=
  tendsto_inner_limits (fun x y => F (Fin.snoc x y)) G L (hF.comp (snoc_tendsto m)) hG

#print axioms tendsto_inner_limits
#print axioms iterated_value_unique
#print axioms punctured_pi
#print axioms snoc_tendsto
#print axioms remove_last_limit
end JointIteratedLimit
