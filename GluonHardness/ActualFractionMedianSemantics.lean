import GluonHardness.ActualFractionMedian
import Complexity.Foundations.Data.Finset.Quantile
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

namespace SourceCountingReduction.ActualFractionMedianSemantics
open RationalInterpolationRuntime ActualWeightedThreshold ActualFractionMedian Finset

 theorem filter_length {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length=(univ.filter (fun i : Fin xs.length => p (xs.get i)=true)).card := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons]
    rw [Fin.card_filter_univ_succ]
    simp only [List.get_eq_getElem,List.getElem_cons_zero,Fin.val_zero,Fin.val_succ,List.getElem_cons_succ]
    simp only [List.filter_cons]
    split <;> simp_all

 theorem le_real (a b : Fraction) (ha : a.2≠0) (hb : b.2≠0) :
    lessEqual a b=true ↔ (value a : Real)≤(value b : Real) := by
  rw [lessEqual_correct a b ha hb]
  exact_mod_cast Iff.rfl

 theorem balanced_iff (xs : List Fraction) (hv : ∀a∈xs,a.2≠0)
    (a : Fraction) (ha : a.2≠0) : balanced xs a=true ↔
    xs.length≤2*(univ.filter (fun i : Fin xs.length => (value (xs.get i) : Real)≤value a)).card ∧
    xs.length≤2*(univ.filter (fun i : Fin xs.length => (value a : Real)≤value (xs.get i))).card := by
  classical
  simp only [balanced,Bool.and_eq_true,decide_eq_true_eq,filter_length]
  have h₁ (i : Fin xs.length) := le_real (xs.get i) a (hv _ (List.get_mem _ _)) ha
  have h₂ (i : Fin xs.length) := le_real a (xs.get i) ha (hv _ (List.get_mem _ _))
  simp_rw [h₁,h₂]

 theorem median_mem_balanced (xs : List Fraction) (hne : xs≠[])
    (hv : ∀a∈xs,a.2≠0) : median xs∈xs ∧ balanced xs (median xs)=true := by
  classical
  have hlen : 0<xs.length := List.length_pos_iff.mpr hne
  obtain ⟨i,hi,hlo,hhi⟩ := (univ : Finset (Fin xs.length)).exists_median
    ⟨⟨0,hlen⟩,mem_univ _⟩ (fun i => (value (xs.get i) : Real))
  have hb : balanced xs (xs.get i)=true := (balanced_iff xs hv _ (hv _ (List.get_mem _ _))).mpr
    (by simpa using And.intro hlo hhi)
  have hm : xs.get i∈xs.filter (balanced xs) := List.mem_filter.mpr ⟨List.get_mem _ _,hb⟩
  have hn : xs.filter (balanced xs)≠[] := by intro hh; simpa [hh] using hm
  have hout : median xs∈xs.filter (balanced xs) := by
    unfold median
    cases he : xs.filter (balanced xs) with
    | nil => exact (hn he).elim
    | cons a as => simp
  exact List.mem_filter.mp hout

 theorem median_valid (xs : List Fraction) (hv : ∀a∈xs,a.2≠0) : (median xs).2≠0 := by
  by_cases hn : xs=[]
  · subst xs; norm_num [median]
  · exact hv _ (median_mem_balanced xs hn hv).1

theorem rank_accuracy {ι : Type} [Fintype ι] (v : ι → Real) (m μ t : Real)
    (hlo : Fintype.card ι≤2*(univ.filter (fun i => v i≤m)).card)
    (hhi : Fintype.card ι≤2*(univ.filter (fun i => m≤v i)).card)
    (hg : Fintype.card ι<2*(univ.filter (fun i => |v i-μ|≤t)).card) : |m-μ|≤t := by
  classical
  have lower : μ-t≤m := by
    by_contra hm
    have hd : Disjoint (univ.filter (fun i => v i≤m))
        (univ.filter (fun i => |v i-μ|≤t)) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      have hi := (mem_filter.mp hi).2
      have hj := (abs_le.mp (mem_filter.mp hj).2).1
      linarith
    have hc := card_le_univ ((univ.filter (fun i => v i≤m)) ∪
        (univ.filter (fun i => |v i-μ|≤t)))
    rw [card_union_of_disjoint hd] at hc
    omega
  have upper : m≤μ+t := by
    by_contra hm
    have hd : Disjoint (univ.filter (fun i => m≤v i))
        (univ.filter (fun i => |v i-μ|≤t)) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      have hi := (mem_filter.mp hi).2
      have hj := (abs_le.mp (mem_filter.mp hj).2).2
      linarith
    have hc := card_le_univ ((univ.filter (fun i => m≤v i)) ∪
        (univ.filter (fun i => |v i-μ|≤t)))
    rw [card_union_of_disjoint hd] at hc
    omega
  rw [abs_le]
  constructor <;> linarith

theorem median_accuracy (xs : List Fraction) (hv : ∀a∈xs,a.2≠0) (μ t : Real)
    (hg : xs.length<2*(univ.filter (fun i : Fin xs.length => |(value (xs.get i) : Real)-μ|≤t)).card) :
    |(value (median xs) : Real)-μ|≤t := by
  classical
  have hn : xs≠[] := by intro he; subst xs; simp at hg
  have hm := median_mem_balanced xs hn hv
  have hb := (balanced_iff xs hv _ (hv _ hm.1)).mp hm.2
  apply rank_accuracy (fun i : Fin xs.length => (value (xs.get i) : Real))
  · simpa using hb.1
  · simpa using hb.2
  · simpa using hg

#print axioms rank_accuracy
#print axioms median_accuracy
#print axioms filter_length
#print axioms balanced_iff
#print axioms median_mem_balanced
#print axioms median_valid
end SourceCountingReduction.ActualFractionMedianSemantics
