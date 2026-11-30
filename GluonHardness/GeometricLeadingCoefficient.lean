import GluonHardness.GeometricLineGraphWeights

noncomputable section
namespace GeometricHamiltonian.Labels
open Finset
variable {m : ℕ} (G : Labels m)

def inside (C : Finset (Pair m)) := ∀ e∈C,G.shared e
def hamiltonian := ∃ C∈cycles m,G.inside C
def leading : ℚ := by
  classical
  exact ∑ C ∈ cycles m, if G.inside C then ∏ e∈C,(G.scaleSquare e)⁻¹ else 0
def eta (m : ℕ) := ((m:ℚ)^2)⁻¹ ^ m
def continued (t : ℚ) := cycleSum fun e => (G.d t e)⁻¹

private theorem inside_weight (hm : 3≤m) {C : Finset (Pair m)} (hc : C∈cycles m)
    (hg : G.inside C) : eta m ≤ ∏ e ∈ C,(G.scaleSquare e)⁻¹ := by
  obtain ⟨hn,hs⟩ := cycle_edges hm hc
  calc
    _ = ∏ _e∈C,((m:ℚ)^2)⁻¹ := by simp [eta,hn]
    _ ≤ _ := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro e he
      obtain ⟨_,h₁,h₂⟩ := G.shared_formula (hs he) (hg e he) 1
      exact inv_anti₀ (by linarith) h₂

theorem leading_gap (hm : 3≤m) :
    (¬G.hamiltonian → G.leading=0) ∧ (G.hamiltonian → eta m ≤ G.leading) := by
  classical
  constructor
  · intro h; apply sum_eq_zero
    intro C hc
    exact if_neg (fun hg => h ⟨C,hc,hg⟩)
  · rintro ⟨C,hc,hg⟩
    unfold leading
    have h := single_le_sum (f:=fun C => if G.inside C then ∏ e∈C,(G.scaleSquare e)⁻¹ else 0)
      (s:=cycles m) (fun C hC => by
        split
        next hw => exact (show 0≤eta m by unfold eta; positivity).trans (G.inside_weight hm hC hw)
        next => exact le_rfl) hc
    rw [if_pos hg] at h
    exact (G.inside_weight hm hc hg).trans h

private theorem term_bounds {e : Pair m} (he : e∈pairs m) {t : ℚ}
    (ht : 0<t) (htm : t*m≤1/2) (ht₁ : t≤1) :
    |t*(G.d t e)⁻¹|≤4 ∧ (¬G.shared e → |t*(G.d t e)⁻¹|≤4*t) := by
  by_cases hs : G.shared e
  · obtain ⟨hd,hl,_⟩ := G.shared_formula he hs t
    have hv : t*(G.d t e)⁻¹=(G.scaleSquare e)⁻¹ := by rw [hd,mul_inv_rev]; field_simp
    rw [hv,abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact ⟨(inv_le_one_of_one_le₀ hl).trans (by norm_num),fun h => (h hs).elim⟩
  · have hd := G.nonshared_bound hs ht htm
    have hi := inv_anti₀ (by norm_num : (0:ℚ)<1/4) hd
    norm_num at hi
    rw [abs_mul,abs_of_pos ht,abs_inv]
    have h := mul_le_mul_of_nonneg_left hi ht.le
    constructor <;> first | linarith | exact fun _ => by linarith

theorem nuisance (hm : 3≤m) {t : ℚ} (ht : 0<t) (htm : t*m≤1/2) (ht₁ : t≤1) :
    |t^m*G.continued t-G.leading|≤m.factorial*4^m*t := by
  classical
  let w := fun e => t*(G.d t e)⁻¹
  have scaled : t^m*G.continued t = ∑ C∈cycles m,∏ e∈C,w e := by
    unfold continued cycleSum
    rw [mul_sum]; apply sum_congr rfl
    intro C hc
    simp [w,prod_mul_distrib,(cycle_edges hm hc).1]
  rw [scaled,leading,←sum_sub_distrib]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _C∈cycles m,4^m*t := by
      apply sum_le_sum
      intro C hc
      obtain ⟨hn,hsub⟩ := cycle_edges hm hc
      by_cases hg : G.inside C
      · rw [if_pos hg]
        have eq : (∏ e ∈ C,w e) = ∏ e∈C,(G.scaleSquare e)⁻¹ := by
          apply prod_congr rfl
          intro e he
          obtain ⟨hd,_,_⟩ := G.shared_formula (hsub he) (hg e he) t
          dsimp [w]; rw [hd,mul_inv_rev]; field_simp
        rw [eq,sub_self,abs_zero]; positivity
      · rw [if_neg hg,sub_zero,Finset.abs_prod]
        obtain ⟨e,he,hbad⟩ : ∃ e∈C,¬ G.shared e := by simpa [inside] using hg
        rw [←mul_prod_erase _ _ he]
        have hrest : (∏ x ∈ C.erase e,|w x|) ≤ ∏ _x∈C.erase e,(4:ℚ) :=
          prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun x hx =>
            (G.term_bounds (hsub (mem_of_mem_erase hx)) ht htm ht₁).1)
        have h := mul_le_mul (G.term_bounds (hsub he) ht htm ht₁ |>.2 hbad)
          hrest (by positivity) (by positivity)
        have hk : (C.erase e).card+1=m := by rw [card_erase_of_mem he,hn]; omega
        simpa [w,←hk,pow_succ,mul_comm,mul_left_comm,mul_assoc] using h
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      have hn : ((cycles m).card:ℚ)≤m.factorial := by exact_mod_cast cycle_count m
      exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq (by ring)

theorem decision_threshold (hm : 3≤m) {t x : ℚ} (ht : 0<t) (htm : t*m≤1/2) (ht₁ : t≤1)
    (hb : m.factorial*4^m*t≤eta m/32) (hx : |x-t^m*G.continued t|≤eta m/16) :
    (G.hamiltonian ↔ eta m/2 < x) ∧
    (¬G.hamiltonian → |x|≤3*eta m/32) ∧ (G.hamiltonian → 29*eta m/32≤x) := by
  have hm' : (0:ℚ)<m := by exact_mod_cast (by omega : 0<m)
  have hp : 0<eta m := by unfold eta; positivity
  have h := (G.nuisance hm ht htm ht₁).trans hb
  have hcum := abs_add_le (x-t^m*G.continued t) (t^m*G.continued t-G.leading)
  rw [sub_add_sub_cancel] at hcum
  have no (hn : ¬G.hamiltonian) : |x|≤3*eta m/32 := by
    simp only [(G.leading_gap hm).1 hn,sub_zero] at hcum h; linarith
  have yes (hy : G.hamiltonian) : 29*eta m/32≤x := by
    have := (G.leading_gap hm).2 hy
    linarith [neg_le_abs (x-G.leading)]
  refine ⟨⟨fun hy => by linarith [yes hy],fun hh => ?_⟩,no,yes⟩
  by_contra hn
  linarith [no hn,le_abs_self x]

end GeometricHamiltonian.Labels
