import GluonHardness.RealSliceFiniteQuery
import GluonHardness.DDMPrecisionFloor

namespace Color.PhysicalPairInvariants
open FourGluonSeed MultiSoftFiniteKinematics TreePartitions RationalPolarizationFrame
open RationalMomentumHeight RealSliceFiniteQuery RealNullSpinors DDMColorContraction

theorem pair_nonzero {m : ℕ} (p : Fin (4+m) → RationalMomentumHeight.Q4)
    (hn : ∀ i, FourGluonSeed.dot (liftQ (p i)) (liftQ (p i))=0)
    (hc : AllChannelsNonzero (fun i => liftQ (p i))) (i j : Fin (4+m)) (hij : i≠j) :
    invariant (p i) (p j)≠0 := by
  let v := fun k => liftQ (p k)
  let S : Finset (Fin (4+m)) := {i,j}
  have hs : S.card=2 := by simp [S,hij]
  have hs' : 2≤Sᶜ.card := by rw [Finset.card_compl,hs]; simp; omega
  have H := hc S hs.ge hs'
  have hsum : subsetMomentum v S=v i+v j := by simp [subsetMomentum,S,hij]
  change FourGluonSeed.dot (subsetMomentum v S) (subsetMomentum v S)≠0 at H
  rw [hsum,TreeWardTheorem.dot_add_left,TreeAmplitudeModel.dot_add_right,
    TreeAmplitudeModel.dot_add_right,hn,hn,TreeAmplitudeModel.dot_comm (v j) (v i)] at H
  intro h
  apply H
  have h' : (2:ℝ)*FourGluonSeed.dot (v i) (v j)=0 := by
    rw [dot_cast]
    exact_mod_cast h
  linarith

theorem pair_bounds {m L : ℕ} (p : Fin (4+m) → RationalMomentumHeight.Q4)
    (E : Fin (4+m) → Fin 2 → R4) (h : Admissible (fun i => liftQ (p i)) E)
    (hp : ∀ i,Height L (p i)) (i j : Fin (4+m)) (hij : i≠j) :
    1/(2:ℚ)^(8*L)≤|invariant (p i) (p j)| ∧ |invariant (p i) (p j)|≤8*(2:ℚ)^(2*L) :=
  RationalMomentumHeight.pair_bounds (hp i) (hp j) (pair_nonzero p h.null h.channels i j hij)

theorem signed_ddm_floor (g : ℂ) (hg : g≠0) : ∃ C : ℕ, ∀ {m L : ℕ}
    (p : Fin (4+m) → RationalMomentumHeight.Q4) (E : Fin (4+m) → Fin 2 → R4)
    (_h : Admissible (fun i => liftQ (p i)) E) (_hp : ∀ i,Height L (p i)),
    ∃ (s : Fin (4+m) → Spinor) (e : Fin (4+m) → ℝ),
      (∀ i,e i=1 ∨ e i= -1) ∧ (∀ i,liftQ (p i)=e i • momentumOf (s i)) ∧
      ∀ (a b : Fin (4+m)) (l : List (Fin (4+m))), a≠b → a∉l → b∉l → l.Nodup →
      ((2:ℝ)^(C*(l.length+2)*(L+1)))⁻¹ ≤ ∑ c,Complex.normSq (ddm g s a b l c) := by
  obtain ⟨C,hC⟩ := DDMPrecisionFloor.all_colors g hg
  refine ⟨C,?_⟩
  intro m L p E h hp
  choose e s he hs using fun i => exists_signed (liftQ (p i)) (h.null i)
  exact ⟨s,e,he,hs,hC L p hp (pair_nonzero p h.null h.channels) s e he hs⟩

end Color.PhysicalPairInvariants
