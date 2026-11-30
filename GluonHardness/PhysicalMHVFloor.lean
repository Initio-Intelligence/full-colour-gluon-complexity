import GluonHardness.PhysicalParkeTaylor
import GluonHardness.PhysicalPairInvariants
noncomputable section
namespace Color.PhysicalMHVFloor
open FourGluonSeed (R4 dot)
open TreePartitions TreeInclusiveBasis MultiSoftFiniteKinematics RealNullSpinors SpinorEikonal
open PhysicalParkeTaylor DDMColorContraction ColorProjectionBound ProjectedParkeTaylor FixedCouplingTreeMagnitude
open RationalPolarizationFrame
variable {m : ℕ}
abbrev Leg (m : ℕ) := Fin (4+m)
def middle (a r : Leg m) := ((Finset.univ.erase r).erase a).toList
theorem middle_length (a r : Leg m) (h : a≠r) : (middle a r).length+2=4+m := by
  have ha : a∈Finset.univ.erase r := by simp [h]
  simp only [middle,Finset.length_toList,Finset.card_erase_of_mem ha,Finset.card_erase_of_mem (Finset.mem_univ r),
    Finset.card_univ,Fintype.card_fin]; omega
theorem left_out (a r : Leg m) : a∉middle a r := by simp [middle]
theorem right_out (a r : Leg m) : r∉middle a r := by simp [middle]
theorem pair_regular (p : Leg m → R4) (hn : ∀ i,dot (p i) (p i)=0) (hc : AllChannelsNonzero p)
    (i j : Leg m) (h : i≠j) : 2*dot (p i) (p j)≠0 := by
  have hs : ({i,j} : Finset (Leg m)).card=2 := Finset.card_pair h
  have H := hc {i,j} hs.ge (by rw [Finset.card_compl,Fintype.card_fin,hs]; omega)
  simp only [subsetMomentum,Finset.sum_pair h,TreeWardTheorem.dot_add_left,TreeAmplitudeModel.dot_add_right,
    hn,zero_add,add_zero,TreeAmplitudeModel.dot_comm (p j) (p i)] at H
  rwa [two_mul]

theorem spinor_regular (p : Leg m → R4) (u : Leg m → Spinor) (e : Leg m → ℝ)
    (hn : ∀ i,dot (p i) (p i)=0) (hc : AllChannelsNonzero p) (he : ∀ i,e i=1 ∨ e i= -1)
    (hp : ∀ i,p i=e i • momentumOf (u i)) (i j : Leg m) (h : i≠j) : bracket (u i) (u j)≠0 := by
  intro hz; have H := signed_bracket_normSq (he i) (he j) (hp i) (hp j)
  rw [hz,map_zero] at H
  exact (pair_regular p hn hc i j h) (abs_eq_zero.mp H.symm)

/-- For real conserved, regular null momenta, the true coupled color
contraction in a physical helicity frame is the projected MHV formula. -/
theorem contraction (g : ℂ) (p : Leg m → R4) (u : Leg m → Spinor) (e : Leg m → ℝ) (a r : Leg m) (har : a≠r)
    (hn : ∀ i,dot (p i) (p i)=0) (hc : AllChannelsNonzero p) (hcons : ∑ i,p i=0)
    (he : ∀ i,e i=1 ∨ e i= -1) (hp : ∀ i,p i=e i • momentumOf (u i)) :
    contract (direction a r) (helicityComponent g p (PhysicalParkeTaylor.basis u e a r) (helicities a r) r)=
      projected g u a r (middle a r) := by
  rw [←ddm_projection har g u (middle a r) (left_out a r) (right_out a r)]
  congr 1; funext c
  unfold helicityComponent; simp only [helicity]
  apply PhysicalParkeTaylor.dressed p u e a r har he hp (spinor_regular p u e hn hc he hp) (hc.internal r) hcons
  · exact Finset.nodup_toList _
  · simp [middle]
  · have := middle_length a r har; omega

theorem projection_le (g : ℂ) (p : Leg m → R4) (E : Leg m → Fin 2 → R4)
    (u : Leg m → Spinor) (e : Leg m → ℝ) (a r : Leg m) (har : a≠r)
    (hn : ∀ i,dot (p i) (p i)=0) (hc : AllChannelsNonzero p) (hcons : ∑ i,p i=0) (hE : PhysicalBasis p E)
    (he : ∀ i,e i=1 ∨ e i= -1) (hp : ∀ i,p i=e i • momentumOf (u i)) :
    Complex.normSq (projected g u a r (middle a r))≤helicityNorm g p E r := by
  rw [←contraction g p u e a r har hn hc hcons he hp]
  refine (physical_contraction ..).trans_eq ?_
  rw [factor,factor,squaredNorm_basis_independent p _ E r hcons hn (hc.momenta_nonzero hn) hc.internal
    (basis_physical p u e a r har he hp (spinor_regular p u e hn hc he hp)) hE]

def invariantBound (g : ℂ) (p : Leg m → R4) (a r : Leg m) :=
  2^(4+m-2)*Complex.normSq g^(4+m-2)*|2*dot (p a) (p r)|^(4+m)/
    ((middle a r).map (fun j => |2*dot (p a) (p j)| * |2*dot (p j) (p r)|)).prod

/-- The explicit invariant lower bound and strict positivity on the physical
domain. The input basis is arbitrary, and the coupling may be complex. -/
theorem lower_bound (g : ℂ) (hg : g≠0) (p : Leg m → R4) (E : Leg m → Fin 2 → R4)
    (a r : Leg m) (har : a≠r) (hn : ∀ i,dot (p i) (p i)=0) (hc : AllChannelsNonzero p)
    (hcons : ∑ i,p i=0) (hE : PhysicalBasis p E) :
    0 < invariantBound g p a r ∧ invariantBound g p a r≤helicityNorm g p E r := by
  have H := middle_length a r har
  have L : (middle a r).length=4+m-2 := by omega
  choose e u he hp using fun i => exists_signed (p i) (hn i)
  have hle := projection_le g p E u e a r har hn hc hcons hE he hp
  rw [norm_eq_invariants g u p e he hp a r _ (spinor_regular p u e hn hc he hp) har (left_out a r)
    (right_out a r) (Finset.nodup_toList _),H,L] at hle
  refine ⟨?_,hle⟩
  have pos (i j : Leg m) (h : i≠j) : 0 < |2*dot (p i) (p j)| := abs_pos.mpr (pair_regular p hn hc i j h)
  have den : 0<((middle a r).map (fun j => |2*dot (p a) (p j)| * |2*dot (p j) (p r)|)).prod := by
    apply List.prod_pos; intro x hx; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact mul_pos (pos _ _ (fun h => left_out a r (h ▸ hj))) (pos _ _ (fun h => right_out a r (h ▸ hj)))
  unfold invariantBound; exact div_pos (mul_pos (mul_pos (by positivity) (pow_pos (Complex.normSq_pos.mpr hg) _))
    (pow_pos (pos a r har) _)) den

/-- The dyadic floor now holds for the actual physical inclusive tree. -/
theorem rational_floor_at (g : ℂ) (k : ℕ) (hk : ((2:ℝ)^k)⁻¹≤Complex.normSq g) : ∀ {m L : ℕ}
    (p : Leg m → RationalMomentumHeight.Q4) (E : Leg m → Fin 2 → R4)
    (_ht : ∀ i,RationalMomentumHeight.Height L (p i)) (r : Leg m),
    let v := fun i => liftQ (p i)
    (∀ i,dot (v i) (v i)=0) → AllChannelsNonzero v → (∑ i,v i)=0 → PhysicalBasis v E →
    ((2:ℝ)^((k+20)*(4+m)*(L+1)))⁻¹≤helicityNorm g v E r := by
  intro m L p E ht r v hn hc hcons hE
  let a : Leg m := if r=0 then 1 else 0
  have har : a≠r := by
    by_cases h : r=0
    · subst r; change (if (0:Leg m)=0 then 1 else 0)≠0; rw [if_pos rfl]; intro eq; have hh := congrArg Fin.val eq; simp [Fin.val_one, Nat.mod_eq_of_lt (by omega : 1<4+m)] at hh
    · simpa [a,h] using Ne.symm h
  choose e u he hp using fun i => exists_signed (v i) (hn i)
  have H := ProjectedPrecisionFloor.projected_floor_at g k hk L p ht (PhysicalPairInvariants.pair_nonzero p hn hc) u e he hp a r _ har
    (left_out a r) (right_out a r) (Finset.nodup_toList _)
  rw [middle_length a r har] at H
  exact H.trans (projection_le g v E u e a r har hn hc hcons hE he hp)

theorem rational_floor (g : ℂ) (hg : g≠0) : ∃ C : ℕ, ∀ {m L : ℕ}
    (p : Leg m → RationalMomentumHeight.Q4) (E : Leg m → Fin 2 → R4)
    (_ht : ∀ i,RationalMomentumHeight.Height L (p i)) (r : Leg m),
    let v := fun i => liftQ (p i)
    (∀ i,dot (v i) (v i)=0) → AllChannelsNonzero v → (∑ i,v i)=0 → PhysicalBasis v E →
    ((2:ℝ)^(C*(4+m)*(L+1)))⁻¹≤helicityNorm g v E r := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (Complex.normSq g)⁻¹ (by norm_num : (1:ℝ)<2)
  exact ⟨k+20,rational_floor_at g k (by
    simpa using inv_anti₀ (inv_pos.mpr (Complex.normSq_pos.mpr hg)) hk.le)⟩

end Color.PhysicalMHVFloor
