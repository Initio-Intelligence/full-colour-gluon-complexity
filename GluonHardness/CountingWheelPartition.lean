import GluonHardness.CountingWheelCardinality
import GluonHardness.CountingCoalitionAverage
import GluonHardness.CubicIndependentMultiplicity

/-! Exact finite sum over maximum wheel colorings after the edge ports have
been uniformly averaged. The actual compiled graph must still be shown to
produce this projected partition. -/
noncomputable section
namespace CountingWheelPartition
open scoped BigOperators
open CountingCoalitionAverage CubicIndependentMultiplicity
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable

abbrev Config (N : Nat) := {v : Fin N → Fin 7 → Fin 64 // ∀i,CountingWheelLocal.score (v i)=12}
def states {N : Nat} (v : Config N) : Fin N → Bool := fun i => decide (v.1 i 0=v.1 i 1)
abbrev Wheel (s : Bool) :=
  {c : Fin 7 → Fin 64 // CountingWheelLocal.score c=12 ∧ decide (c 0=c 1)=s}

def fiberEquiv {N : Nat} (s : Fin N → Bool) : {v : Config N // states v=s} ≃ (∀i,Wheel (s i)) where
  toFun v i := ⟨v.1.1 i, v.1.2 i, congrFun v.2 i⟩
  invFun cs := ⟨⟨fun i => (cs i).1,fun i => (cs i).2.1⟩,funext (fun i => (cs i).2.2)⟩
  left_inv v := rfl
  right_inv cs := rfl

theorem wheel_card (s : Bool) : Fintype.card (Wheel s) = if s=true then 16003008 else 15249024 := by
  classical
  cases s
  · simpa [Wheel] using CountingWheelLocal.unselected_card_64
  · simpa [Wheel] using CountingWheelLocal.selected_card_64

theorem fiber_card {N : Nat} (s : Fin N → Bool) :
    Fintype.card {v : Config N // states v=s} = ∏i, if s i=true then 16003008 else 15249024 := by
  classical
  rw [Fintype.card_congr (fiberEquiv s),Fintype.card_pi]
  simp_rw [wheel_card]

def Independent {N M : Nat} (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (s : Fin N → Bool) : Prop :=
  ∀e,¬(s (ι (e,0)).1=true ∧ s (ι (e,1)).1=true)

def independentCount {N M : Nat} (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (k : Nat) : Nat :=
  (Finset.univ.filter (fun s : Fin N → Bool => selectedCount s=k ∧ Independent ι s)).card

def edgeProduct {N M : Nat} (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (s : Fin N → Bool) : Rat :=
  ∏e, logicalKernel (s (ι (e,0)).1) (s (ι (e,1)).1)

def partition {N M : Nat} (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (k : Nat) : Rat :=
  ∑v : Config N, if selectedCount (states v)=k then edgeProduct ι (states v) else 0

def factor (N M k : Nat) : Rat :=
  ((16003008 : Rat)^k * 15249024^(N-k)) * ((1876833/8)^ (3*k) * 242172^(M-3*k))

theorem factor_pos (N M k : Nat) : 0<factor N M k := by unfold factor; positivity

theorem edgeProduct_eq {N M : Nat} (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3))
    (s : Fin N → Bool) (hi : Independent ι s) :
    edgeProduct ι s = ∏e, if s (ι (e,0)).1=true ∨ s (ι (e,1)).1=true
      then (1876833 : Rat)/8 else 242172 := by
  apply Finset.prod_congr rfl
  intro e _
  have h := hi e
  cases hl : s (ι (e,0)).1 <;> cases hr : s (ι (e,1)).1 <;> simp_all [logicalKernel]

theorem edgeProduct_zero {N M : Nat} (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3))
    (s : Fin N → Bool) (hi : ¬Independent ι s) : edgeProduct ι s=0 := by
  classical
  unfold Independent at hi
  push_neg at hi
  obtain ⟨e,hl,hr⟩ := hi
  apply Finset.prod_eq_zero (Finset.mem_univ e)
  simp [logicalKernel,hl,hr]

theorem partition_by_states {N M : Nat} (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (k : Nat) :
    partition ι k = ∑s : Fin N → Bool,
      (∏i, if s i=true then (16003008 : Rat) else 15249024) *
        (if selectedCount s=k then edgeProduct ι s else 0) := by
  classical
  unfold partition
  rw [← Fintype.sum_fiberwise' states (fun s => if selectedCount s=k then edgeProduct ι s else 0)]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,fiber_card,Nat.cast_prod,Nat.cast_ite,Nat.cast_ofNat]

theorem partition_count {N M : Nat} (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (k : Nat) :
    partition ι k = factor N M k * (independentCount ι k : Rat) := by
  classical
  rw [partition_by_states]
  have hs (s : Fin N → Bool) :
      (∏i, if s i=true then (16003008 : Rat) else 15249024) *
        (if selectedCount s=k then edgeProduct ι s else 0) =
      if selectedCount s=k ∧ Independent ι s then factor N M k else 0 := by
    by_cases hk : selectedCount s=k
    · by_cases hi : Independent ι s
      · simp only [hk,hi,true_and,ite_true]
        rw [edgeProduct_eq ι s hi]
        simpa only [factor,hk] using fixed_size_factor ι s hi
          (16003008 : Rat) 15249024 (1876833/8) 242172
      · simp [hk,hi,edgeProduct_zero ι s hi]
    · simp [hk]
  simp_rw [hs]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_zero,add_zero]
  rw [mul_comm]
  rfl

theorem bonus_eq_selectedCount {N : Nat} (v : Config N) :
    CoalitionLocalGadget.globalBonus v.1 = (selectedCount (states v) : Int) := by
  simp only [CoalitionLocalGadget.globalBonus,CoalitionLocalGadget.eqWeight,
    selectedCount,states,Finset.card_filter,decide_eq_true_eq,Nat.cast_sum,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

def port {N : Nat} (v : Config N) (i : Fin N) (p : Fin 3) : CountingCoalitionTransfer.Pair 64 :=
  (v.1 i (CoalitionLocalGadget.corner p),v.1 i (CoalitionLocalGadget.corner (CoalitionLocalGadget.nextCorner p)))

theorem port_state {N : Nat} (v : Config N) (i : Fin N) (p : Fin 3) :
    decide ((port v i p).1=(port v i p).2) = states v i := by
  unfold port states
  simp only [CountingWheelLocal.max_port_eq_iff (v.1 i) (v.2 i) p]

#print axioms fiber_card
#print axioms partition_count
end CountingWheelPartition
