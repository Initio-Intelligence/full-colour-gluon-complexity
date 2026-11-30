import GluonHardness.HistogramCounting
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring

/-! Literal four-loop enumeration of all five-count spectral histograms. -/
namespace EncodedHistogramEnumeration
open Color
abbrev Quad := Nat × Nat × Nat × Nat

def sumFour (q : Quad) : Nat := q.1+q.2.1+q.2.2.1+q.2.2.2

def candidates (m : Nat) : List Quad :=
  (List.range (m+1)) ×ˢ ((List.range (m+1)) ×ˢ
    ((List.range (m+1)) ×ˢ (List.range (m+1))))

def indices (m : Nat) : List Quad := (candidates m).filter (fun q => decide (sumFour q≤m))

def histogram (m : Nat) (q : Quad) : Histogram :=
  ⟨q.1,q.2.1,q.2.2.1,q.2.2.2,m-sumFour q⟩

def enumerate (m : Nat) : List Histogram := (indices m).map (histogram m)

theorem mem_indices (m : Nat) (q : Quad) : q∈indices m ↔ sumFour q≤m := by
  constructor
  · intro h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  · intro h
    apply List.mem_filter.mpr
    constructor
    · rcases q with ⟨a,b,c,d⟩
      simp only [candidates,List.mem_product,List.mem_range]
      change a+b+c+d≤m at h
      omega
    · simp only [h,decide_true]

theorem histogram_total (m : Nat) (q : Quad) (hq : q∈indices m) : (histogram m q).total=m := by
  have h := (mem_indices m q).mp hq
  simp only [histogram,Histogram.total]
  unfold sumFour at *
  omega

theorem histogram_injective (m : Nat) : Function.Injective (histogram m) := by
  intro q r h
  exact congrArg (fun h : Histogram => (h.h1,h.h20,h.h27,h.hs)) h

theorem mem_enumerate (m : Nat) (h : Histogram) : h∈enumerate m ↔ h.total=m := by
  constructor
  · intro hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    exact histogram_total m q hq
  · intro ht
    have hsum : sumFour (h.h1,h.h20,h.h27,h.hs)≤m := by
      unfold Histogram.total at ht
      change h.h1+h.h20+h.h27+h.hs≤m
      omega
    refine List.mem_map.mpr ⟨(h.h1,h.h20,h.h27,h.hs),(mem_indices _ _).mpr hsum,?_⟩
    apply Histogram.ext <;> simp only [histogram,sumFour]
    unfold Histogram.total at ht
    omega

theorem indices_nodup (m : Nat) : (indices m).Nodup := by
  apply List.Nodup.filter
  exact List.nodup_range.product (List.nodup_range.product (List.nodup_range.product List.nodup_range))

theorem enumerate_nodup (m : Nat) : (enumerate m).Nodup :=
  (indices_nodup m).map (histogram_injective m)

theorem candidates_length (m : Nat) : (candidates m).length=(m+1)^4 := by
  simp only [candidates,List.length_product,List.length_range]
  ring

theorem enumerate_length_le (m : Nat) : (enumerate m).length≤(m+1)^4 := by
  rw [enumerate,List.length_map,← candidates_length]
  exact List.length_filter_le _ _

def histogramAt (m : Nat) (i : Fin (enumerate m).length) : Histogram.FixedTotal m :=
  ⟨(enumerate m).get i,(mem_enumerate m _).mp (List.get_mem _ _)⟩

theorem at_injective (m : Nat) : Function.Injective (histogramAt m) := by
  intro i j h
  exact List.nodup_iff_injective_get.mp (enumerate_nodup m) (congrArg Subtype.val h)

theorem at_surjective (m : Nat) : Function.Surjective (histogramAt m) := by
  intro h
  have hm := (mem_enumerate m h.val).mpr h.property
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
  exact ⟨i,Subtype.ext hi⟩

noncomputable def indexEquiv (m : Nat) : Fin (enumerate m).length ≃ Histogram.FixedTotal m :=
  Equiv.ofBijective (histogramAt m) ⟨at_injective m,at_surjective m⟩

theorem enumerate_length (m : Nat) : (enumerate m).length=Fintype.card (Histogram.FixedTotal m) := by
  simpa using Fintype.card_congr (indexEquiv m)

def power (a : Int) (n : Nat) : Int := (List.replicate n a).prod

def base (m : Nat) (q : Quad) : Int :=
  power 432 q.1 * power 144 q.2.1 * power 176 q.2.2.1 * power 216 q.2.2.2 *
    power 504 (m-sumFour q)

def sample (m : Nat) (q : Quad) : Int × (Int × Int) :=
  (base m q,(if q.1=0 then 1 else 0,base m q))

def samples (m : Nat) : List (Int × (Int × Int)) := (indices m).map (sample m)

theorem base_eq (m : Nat) (q : Quad) : base m q=((histogram m q).product : Int) := by
  simp [base,power,histogram,Histogram.product]

theorem base_pos (m : Nat) (q : Quad) : 0<base m q := by
  rw [base_eq]
  exact_mod_cast Histogram.product_pos (histogram m q)

theorem base_injOn (m : Nat) : Set.InjOn (base m) {q | q∈indices m} := by
  intro q hq r hr he
  apply histogram_injective m
  apply Histogram.eq_of_total_eq_of_product_eq
  · exact (histogram_total m q hq).trans (histogram_total m r hr).symm
  · rw [base_eq,base_eq] at he
    exact_mod_cast he

theorem samples_length (m : Nat) : (samples m).length=(enumerate m).length := by
  simp [samples,enumerate]

theorem samples_den_ne_zero (m : Nat) (s : Int × (Int × Int)) (hs : s∈samples m) : s.2.2≠0 := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
  exact ne_of_gt (base_pos m q)

theorem samples_nodes_nodup (m : Nat) : ((samples m).map Prod.fst).Nodup := by
  rw [samples,List.map_map]
  apply List.Nodup.map_on
  · exact base_injOn m
  · exact indices_nodup m

#print axioms base_injOn
#print axioms samples_nodes_nodup

#print axioms mem_enumerate
#print axioms enumerate_nodup
#print axioms enumerate_length
end EncodedHistogramEnumeration
