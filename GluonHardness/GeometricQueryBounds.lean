import GluonHardness.GeometricKernelInterpolation
import GluonHardness.GeometricDyadicSchedule

noncomputable section
namespace GeometricHamiltonian.Labels
open Finset Polynomial
variable {m : ℕ} (G : Labels m)

def grid (m : ℕ) : ℚ := 2^(exponent m+1)
def upper (m : ℕ) : ℚ := 5*(m:ℚ)^2*((m.choose 2:ℚ)+1)^2
def queryCeiling (m : ℕ) : ℚ := m.factorial*(grid m^2)^m

theorem lattice (i : Fin m) : ∃ a b : ℤ,
    G.xcoord (step m) i*grid m = a ∧ G.ycoord (step m) i*grid m = b := by
  let D : ℤ := 2^exponent m
  let a : ℤ := (G.left i).val
  let b : ℤ := (G.right i).val
  refine ⟨(D+1)*(a+b+2),(D-1)*(a-b),?_,?_⟩ <;>
    simp [xcoord,ycoord,D,a,b,grid,step,pow_succ] <;> field_simp <;> ring

private theorem signed_diff (v : Fin m → Fin m) (e : Pair m) :
    |((v e.1).val:ℚ)-(v e.2).val| ≤ m := by simpa [delta] using delta_bound v e

theorem coordinate_diffs (hm : 3≤m) (e : Pair m) :
    |G.xcoord (step m) e.1-G.xcoord (step m) e.2|≤2*m ∧
    |G.ycoord (step m) e.1-G.ycoord (step m) e.2|≤m := by
  obtain ⟨hp,_,hq,_⟩ := parameters m hm
  let a : ℚ := (G.left e.1).val-(G.left e.2).val
  let b : ℚ := (G.right e.1).val-(G.right e.2).val
  have ha : |a|≤m := signed_diff _ _
  have hb : |b|≤m := signed_diff _ _
  have h₁ : |a+b|≤2*m := by linarith [abs_add_le a b]
  have h₂ : |a-b|≤2*m := by linarith [abs_sub a b]
  have x : G.xcoord (step m) e.1-G.xcoord (step m) e.2 = (1+step m)*(a+b)/2 := by
    unfold xcoord a b; ring
  have y : G.ycoord (step m) e.1-G.ycoord (step m) e.2 = (1-step m)*(a-b)/2 := by
    unfold ycoord a b; ring
  rw [x,y,abs_div,abs_div,abs_mul,abs_mul,abs_of_pos (show 0<1+step m by linarith),
    abs_of_nonneg (show 0≤1-step m by linarith)]
  norm_num only [abs_of_pos (by norm_num : (0:ℚ)<2)]
  constructor
  · have h := mul_le_mul (show 1+step m≤2 by linarith) h₁ (abs_nonneg _) (by norm_num)
    linarith
  · have h := mul_le_mul (show 1-step m≤1 by linarith) h₂ (abs_nonneg _) (by norm_num)
    linarith

private theorem lattice_floor {x : ℚ} {k : ℤ} (hx : x≠0) (h : x*grid m=k) :
    (grid m)⁻¹≤|x| := by
  have hg : 0<grid m := by unfold grid; positivity
  have hk : k≠0 := by intro hz; rw [hz,Int.cast_zero] at h; exact (mul_ne_zero hx hg.ne') h
  have hi : (1:ℤ)≤|k| := by have := abs_pos.mpr hk; omega
  -- The positive grid converts an integer separation to a rational separation.
  rw [←one_div]
  apply (div_le_iff₀ hg).mpr
  rw [←abs_of_pos hg,←abs_mul,h,←Int.cast_abs]; exact_mod_cast hi

theorem q_bounds (hm : 3≤m) {i : ℕ} (hi : i<m.choose 2+1) {e : Pair m} (he : e∈pairs m) :
    (grid m^2)⁻¹≤(G.q (step m) e).eval (node i) ∧
    (G.q (step m) e).eval (node i)≤upper m := by
  let t := step m
  let dx := G.xcoord t e.1-G.xcoord t e.2
  let dy := G.ycoord t e.1-G.ycoord t e.2
  let r : ℚ := i+1
  have hv : (G.q t e).eval (node i)=dx^2+r^2*dy^2 := by simp [q,dx,dy,r,node,mul_comm]
  rw [hv]
  have hr : 1≤r := by dsimp [r]; linarith [Nat.cast_nonneg (α:=ℚ) i]
  have hr' : r≤(m.choose 2:ℚ)+1 := by dsimp [r]; exact_mod_cast (by omega : i+1≤m.choose 2+1)
  have hg : 0<grid m := by unfold grid; positivity
  obtain ⟨hp,htm,hq,_⟩ := parameters m hm
  have hl := G.legal hp htm hq (show r≠0 by linarith)
  have pos := squared_pos hl he
  rw [←G.q_square] at pos
  change 0<(G.q t e).eval (node i) at pos
  rw [hv] at pos
  obtain ⟨a,b,ha,hb⟩ := G.lattice e.1
  obtain ⟨c,d,hc,hd⟩ := G.lattice e.2
  have lx : dx*grid m=(a-c:ℤ) := by simp [dx,t,sub_mul,ha,hc]
  have ly : dy*grid m=(b-d:ℤ) := by simp [dy,t,sub_mul,hb,hd]
  have hr₂ : 1≤r^2 := one_le_pow₀ hr
  constructor
  · have floor {v : ℚ} {z : ℤ} (hn : v≠0) (hl : v*grid m=z) : (grid m^2)⁻¹≤v^2 := by
      have sq := (sq_le_sq₀ (inv_nonneg.mpr hg.le) (abs_nonneg _)).mpr (lattice_floor hn hl)
      simpa using sq
    by_cases hx : dx=0
    · have hy : dy≠0 := by rintro h; simp [hx,h] at pos
      have low := floor hy ly
      nlinarith [mul_nonneg (sub_nonneg.mpr hr₂) (sq_nonneg dy),sq_nonneg dx]
    · linarith [floor hx lx,mul_nonneg (sq_nonneg r) (sq_nonneg dy)]
  · obtain ⟨hx,hy⟩ := G.coordinate_diffs hm e
    have hx₂ : dx^2≤(2*(m:ℚ))^2 := by simpa [dx,t] using
          (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hx
    have hy₂ : dy^2≤(m:ℚ)^2 := by simpa [dy,t] using
          (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hy
    have hrup := (sq_le_sq₀ (show 0≤r by linarith) (by positivity)).mpr hr'
    have hmup : (1:ℚ)≤((m.choose 2:ℚ)+1)^2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℚ) (m.choose 2)])
    unfold upper
    nlinarith [mul_le_mul hrup hy₂ (sq_nonneg _) (sq_nonneg _),
      mul_nonneg (sq_nonneg (m:ℚ)) (sub_nonneg.mpr hmup)]

theorem query_bounds (hm : 3≤m) {i : ℕ} (hi : i < m.choose 2+1) :
    (upper m)⁻¹^m ≤ kernel (G.point (step m) (i+1)) ∧
    kernel (G.point (step m) (i+1)) ≤ queryCeiling m := by
  let w := fun e => ((G.q (step m) e).eval (node i))⁻¹
  have val : kernel (G.point (step m) (i+1))=cycleSum w := by simp [kernel,w,node,q_square]
  have hg : 0<grid m := by unfold grid; positivity
  have bound {C} (hc : C∈cycles m) :
      (upper m)⁻¹^m≤∏ e∈C,w e ∧ (∏ e∈C,w e)≤(grid m^2)^m := by
    obtain ⟨hlen,hsub⟩ := cycle_edges hm hc
    have per (e) (he : e∈C) := G.q_bounds hm hi (hsub he)
    have hn (e) (he : e∈C) : 0<(G.q (step m) e).eval (node i) :=
      lt_of_lt_of_le (by positivity) (per e he).1
    have low := prod_le_prod₀ (s:=C) (f:=fun _ => (upper m)⁻¹) (g:=w)
      (fun _ _ => by unfold upper; positivity) (fun e he => inv_anti₀ (hn e he) (per e he).2)
    have high := prod_le_prod₀ (s:=C) (f:=w) (g:=fun _ => grid m^2)
      (fun e he => inv_nonneg.mpr (hn e he).le) (fun e he => by
        simpa [w] using inv_anti₀ (by positivity) (per e he).1)
    simpa [hlen] using And.intro low high
  rw [val]; unfold cycleSum
  constructor
  · obtain ⟨C,hc⟩ := cycles_nonempty hm
    exact (bound hc).1.trans (single_le_sum (fun C hC =>
      (show 0≤(upper m)⁻¹^m by unfold upper; positivity).trans (bound hC).1) hc)
  · calc
      _ ≤ ∑ _C∈cycles m,(grid m^2)^m := sum_le_sum (fun _ h => (bound h).2)
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul,queryCeiling]
        gcongr; exact_mod_cast cycle_count m

theorem denominator_bounds (hm : 3≤m) {i : ℕ} (hi : i<m.choose 2+1) :
    |(G.denominator (step m)).eval (node i)|≤upper m^(m.choose 2) ∧
    step m^(m.choose 2) ≤ |(G.denominator (step m)).eval (-1)| := by
  obtain ⟨ht,htm,htq,_⟩ := parameters m hm
  simp only [denominator,eval_prod,Finset.abs_prod]
  constructor
  · calc
      _ ≤ ∏ _e∈pairs m,upper m := by
        apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
        intro e he
        obtain ⟨h₁,h₂⟩ := G.q_bounds hm hi he
        rwa [abs_of_nonneg ((show 0≤(grid m^2)⁻¹ by unfold grid; positivity).trans h₁)]
      _ = _ := by simp [pair_count]
  · rw [←pair_count]
    simpa only [prod_const] using prod_le_prod₀ (s:=pairs m) (f:=fun _ => step m)
      (fun _ _ => ht.le) (fun e he => (G.q_neg_one (step m) e).symm ▸ G.abs_d_lower he ht htm htq)

end GeometricHamiltonian.Labels
