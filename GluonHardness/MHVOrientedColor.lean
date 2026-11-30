import GluonHardness.BinaryTreeOrientations
noncomputable section
namespace Color.MHVOrientedColor
open PhysicalColorWordExpansion PhysicalDDMChains BinaryTreeOrientations MHVPlaneTrees
open TreeAmplitudeModel TreeComplexAmplitude
variable {α : Type} [DecidableEq α]

theorem sum_neg (x : Words α) (F : List α → ℂ) : sumWords (negate x) F= -sumWords x F := by
  induction x with
  | nil => simp [sumWords,negate]
  | cons h t ih => obtain ⟨a,w⟩ := h; simp only [negate,sumWords,List.sum_cons,List.map_cons,neg_mul] at *; rw [ih]; ring

theorem sum_app (x y : Words α) (F : List α → ℂ) : sumWords (x++y) F=sumWords x F+sumWords y F := by simp [sumWords]
theorem sum_prefix (z : ℂ×List α) (y : Words α) (F : List α → ℂ) :
    sumWords (prefixWords z y) F=z.1*sumWords y (fun w => F (z.2++w)) := by
  induction y with
  | nil => simp [sumWords,prefixWords]
  | cons h t ih =>
    obtain ⟨a,w⟩ := h
    simp only [prefixWords,sumWords,List.map_cons,List.sum_cons,mul_add] at *; rw [ih,mul_assoc]
theorem sum_concat (x y : Words α) (F : List α → ℂ) :
    sumWords (concat x y) F=sumWords x (fun l => sumWords y (fun r => F (l++r))) := by
  induction x with
  | nil => simp [sumWords,concat]
  | cons z xs ih => change sumWords (prefixWords z y++concat xs y) F=_; rw [sum_app,sum_prefix,ih]; rfl
theorem sum_mul (x : Words α) (c : ℂ) (F : List α → ℂ) :
    sumWords x (fun l => c*F l)=c*sumWords x F := by
  induction x with
  | nil => simp [sumWords]
  | cons z xs ih => simp only [sumWords,List.map_cons,List.sum_cons,mul_add] at *; rw [ih]; ring

theorem sum_congr (x : Words α) (F G : List α → ℂ) (h : ∀ z∈x,F z.2=G z.2) :
    sumWords x F=sumWords x G := by
  apply congrArg List.sum; apply List.map_congr_left; intro z hz; rw [h z hz]

def firstWeight (a : α) (F : List α → ℂ) : List α → ℂ
  | [] => 0
  | i::l => if a=i then F l else 0

theorem first_append (a : α) (l r : List α) (h : l≠[]) (F : List α → ℂ) :
    firstWeight a F (l++r)=firstWeight a (fun w => F (w++r)) l := by
  cases l with
  | nil => contradiction
  | cons _ _ => rfl

theorem labels_nonempty (s : Shape α) : labels s≠[] := by induction s <;> simp_all [labels]

theorem no_first {a : α} {s : Shape α} (h : a∉labels s) (y : Words α) (F : List α → ℂ) :
    sumWords (concat (expansion s) y) (firstWeight a F)=0 := by
  rw [sum_concat]
  have hz (W : Words α) : sumWords W (fun _ => 0)=0 := by simp [sumWords]
  refine (sum_congr _ _ (fun _ => 0) ?_).trans (hz _)
  intro z hmem
  have he := perm_expansion s hmem
  have hne := labels_nonempty s
  cases hw : z.2 with
  | nil => exact (hne (by simpa [hw] using he.symm)).elim
  | cons i l =>
    have hn : a≠i := fun h' => h (he.mem_iff.mp (by simp [hw,h']))
    simpa only [List.cons_append,firstWeight,if_neg hn] using hz y

theorem headed_concat (a : α) (x y : Words α) (F : List α → ℂ) (hne : ∀ z∈x,z.2≠[]) :
    sumWords (concat x y) (firstWeight a F)=sumWords x (firstWeight a (fun l => sumWords y (fun r => F (l++r)))) := by
  rw [sum_concat]; apply sum_congr; intro z hz
  cases hw : z.2 with
  | nil => exact (hne z hz hw).elim
  | cons i l =>
    by_cases hi : a=i
    · simp only [List.cons_append,firstWeight,if_pos hi]
    · simp [List.cons_append,firstWeight,hi,sumWords]

theorem anchored_head (a : α) (s : Shape α) (h : a∈labels s) (hn : (labels s).Nodup) (F : List α → ℂ) :
    sumWords (anchored a s) F=sumWords (expansion s) (firstWeight a F) := by
  have nonempty (t : Shape α) : labels t≠[] := by induction t <;> simp_all [labels]
  induction s generalizing F with
  | leaf i => have hi : a=i := by simpa [labels] using h
              simp [sumWords,anchored,expansion,firstWeight,hi]
  | join t u ht hu =>
    have hd := List.nodup_append'.mp hn
    rw [anchored,expansion,sum_app,sum_neg]
    by_cases ha : a∈labels t
    · have hna := List.disjoint_left.mp hd.2.2 ha
      rw [if_pos ha,no_first hna,neg_zero,add_zero,sum_concat,ht ha hd.1,headed_concat]
      exact fun z hz he => nonempty t (by simpa [he] using (perm_expansion t hz).symm)
    · have ha' := (List.mem_append.mp h).resolve_left ha
      rw [if_neg ha,no_first ha,zero_add,sum_neg,sum_concat,hu ha' hd.2.1,headed_concat]
      exact fun z hz he => nonempty u (by simpa [he] using (perm_expansion u hz).symm)

theorem full {n} (s : BTree n) (hc : (embed s).Canonical) (F : List (Fin n) → ℂ) :
    sumWords (expansion s) F=∑ o∈variants s,sign o*F (labels o) := by
  induction s generalizing F with
  | leaf i => simp [expansion,sumWords,sign,variants,labels]
  | join t u ht hu =>
    change (embed t).Canonical ∧ (embed u).Canonical ∧ least t<least u at hc
    have H (l r : BTree n) (X : ∀ G : List (Fin n) → ℂ,sumWords (expansion l) G=∑ o∈variants l,sign o*G (labels o))
        (Y : ∀ G : List (Fin n) → ℂ,sumWords (expansion r) G=∑ o∈variants r,sign o*G (labels o)) :
        sumWords (concat (expansion l) (expansion r)) F=
          ∑ x∈variants l,∑ y∈variants r,(sign x*sign y)*F (labels (.join x y)) := by
      rw [sum_concat,X]; apply Finset.sum_congr rfl; intro x _
      rw [Y,Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; exact (mul_assoc ..).symm
    rw [expansion,sum_app,sum_neg,H t u (ht hc.1) (hu hc.2.1),H u t (hu hc.2.1) (ht hc.1),variants,
      Finset.sum_union (disjoint_pairs t u hc.2.2.ne),sum_pairs,sum_pairs]
    congr 1
    · apply Finset.sum_congr rfl; intro x hx; apply Finset.sum_congr rfl; intro y hy
      simp only [sign,same_least hx,same_least hy,if_pos hc.2.2,one_mul]
    · rw [←Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro x hx
      rw [←Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro y hy
      simp only [sign,same_least hx,same_least hy,if_neg (not_lt_of_gt hc.2.2),neg_one_mul,neg_mul,one_mul]

end Color.MHVOrientedColor
