import GluonHardness.CountingWheelLocal
import GluonHardness.CountingColorMixerLocal

/-! Exact separation of the logical bonus from local gadget defects. The
strict C>N hypothesis is essential. This is a semantic assembly statement;
the literal global graph score identity and planar compiler are separate. -/
namespace CountingGlobalSeparation
open scoped BigOperators
open CoalitionLocalGadget (edgeScore edge_bound globalBonus globalBonus_bound)
variable {α : Type*} [DecidableEq α] {N M T : Nat}

def baseline (N M T : Nat) : Int := 12*(N : Int)+16*(M : Int)+2*(T : Int)

def base (v : Fin N → Fin 7 → α) (e : Fin M → Fin 14 → α)
    (t : Fin T → α × (Fin 4 → α)) : Int :=
  (∑i, CountingWheelLocal.score (v i)) + (∑j, edgeScore (e j)) +
    (∑h, CountingColorMixerLocal.score (t h).1 (t h).2)

def score (v : Fin N → Fin 7 → α) (e : Fin M → Fin 14 → α)
    (t : Fin T → α × (Fin 4 → α)) (C : Int) : Int := C*base v e t+globalBonus v

theorem base_bound (v : Fin N → Fin 7 → α) (e : Fin M → Fin 14 → α)
    (t : Fin T → α × (Fin 4 → α)) : base v e t ≤ baseline N M T := by
  have hv := Finset.sum_le_sum (s := Finset.univ) (fun i _ => CountingWheelLocal.score_bound (v i))
  have he := Finset.sum_le_sum (s := Finset.univ) (fun j _ => edge_bound (e j))
  have ht := Finset.sum_le_sum (s := Finset.univ)
    (fun h _ => CountingColorMixerLocal.score_bound (t h).1 (t h).2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hv he ht
  unfold base baseline
  linarith

theorem base_max_iff (v : Fin N → Fin 7 → α) (e : Fin M → Fin 14 → α)
    (t : Fin T → α × (Fin 4 → α)) :
    base v e t = baseline N M T ↔
      (∀i,CountingWheelLocal.score (v i)=12) ∧ (∀j,edgeScore (e j)=16) ∧
      (∀h,CountingColorMixerLocal.score (t h).1 (t h).2=2) := by
  constructor
  · intro h
    have hv : ∀i, 0≤12-CountingWheelLocal.score (v i) :=
      fun i => sub_nonneg.mpr (CountingWheelLocal.score_bound (v i))
    have he : ∀j, 0≤16-edgeScore (e j) := fun j => sub_nonneg.mpr (edge_bound (e j))
    have ht : ∀h, 0≤2-CountingColorMixerLocal.score (t h).1 (t h).2 :=
      fun h => sub_nonneg.mpr (CountingColorMixerLocal.score_bound (t h).1 (t h).2)
    have hz : (∑i,(12-CountingWheelLocal.score (v i))) + (∑j,(16-edgeScore (e j))) +
        (∑h,(2-CountingColorMixerLocal.score (t h).1 (t h).2)) = 0 := by
      simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold base baseline at h
      linarith
    have hvsum := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hv i)
    have hesum := Finset.sum_nonneg (s := Finset.univ) (fun j _ => he j)
    have htsum := Finset.sum_nonneg (s := Finset.univ) (fun h _ => ht h)
    refine ⟨?_,?_,?_⟩
    · intro i
      have hi := Finset.single_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin N))) => hv j) (Finset.mem_univ i)
      linarith [hv i]
    · intro j
      have hj := Finset.single_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin M))) => he i) (Finset.mem_univ j)
      linarith [he j]
    · intro h
      have hh := Finset.single_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin T))) => ht j) (Finset.mem_univ h)
      linarith [ht h]
  · rintro ⟨hv,he,ht⟩
    simp only [base,hv,he,ht,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,baseline]
    ring

theorem target_iff (v : Fin N → Fin 7 → α) (e : Fin M → Fin 14 → α)
    (t : Fin T → α × (Fin 4 → α)) (C : Int) (hC : (N : Int)<C) (k : Nat) :
    score v e t C=C*baseline N M T+k ↔
      (∀i,CountingWheelLocal.score (v i)=12) ∧ (∀j,edgeScore (e j)=16) ∧
      (∀h,CountingColorMixerLocal.score (t h).1 (t h).2=2) ∧ globalBonus v=k := by
  constructor
  · intro hs
    have hb := base_bound v e t
    have hg := globalBonus_bound v
    have hpos : 0<C := lt_of_le_of_lt (by positivity) hC
    have hbase : base v e t=baseline N M T := by
      by_contra hn
      have hlt : base v e t≤baseline N M T-1 := by omega
      have hm := mul_le_mul_of_nonneg_left hlt (le_of_lt hpos)
      unfold score at hs
      have hk : (0 : Int)≤k := by positivity
      nlinarith
    obtain ⟨hv,he,ht⟩ := (base_max_iff v e t).mp hbase
    refine ⟨hv,he,ht,?_⟩
    unfold score at hs
    rw [hbase] at hs
    omega
  · rintro ⟨hv,he,ht,hk⟩
    rw [score, (base_max_iff v e t).mpr ⟨hv,he,ht⟩, hk]

#print axioms target_iff
end CountingGlobalSeparation
