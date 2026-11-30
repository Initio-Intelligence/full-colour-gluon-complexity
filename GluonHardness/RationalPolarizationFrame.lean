import GluonHardness.RationalScalarHeight
import GluonHardness.TreeInclusiveBasis

/-! A rational Householder frame in temporal gauge, including the polar axis. -/
namespace Color.RationalPolarizationFrame
open RationalMomentumHeight
abbrev liftQ (p : RationalMomentumHeight.Q4) : FourGluonSeed.R4 := fun i => p i

theorem dot_cast (p q : RationalMomentumHeight.Q4) :
    FourGluonSeed.dot (liftQ p) (liftQ q) = (dot p q : ℚ) := by
  simp [FourGluonSeed.dot, dot, liftQ]

private def column (x y z : ℚ) (a : Fin 2) : RationalMomentumHeight.Q4 :=
  if z=1 then
    if a=0 then ![0,1,0,0] else ![0,0,1,0]
  else if a=0 then ![0,1-x*x/(1-z),-x*y/(1-z),x]
  else ![0,-x*y/(1-z),1-y*y/(1-z),y]

def frame (p : RationalMomentumHeight.Q4) : Fin 2 → RationalMomentumHeight.Q4 :=
  column (p 1/p 0) (p 2/p 0) (p 3/p 0)

private theorem unit {p : RationalMomentumHeight.Q4} (hn : dot p p=0) (he : p 0≠0) :
    (p 1/p 0)^2 + (p 2/p 0)^2 + (p 3/p 0)^2 = 1 := by
  field_simp
  unfold dot at hn
  linear_combination -hn

private theorem spatial {x y z : ℚ} (h : x^2+y^2+z^2=1) (a b : Fin 2) :
    dot ![1,x,y,z] (column x y z a)=0 ∧
    dot (column x y z a) (column x y z b) = -(if a=b then 1 else 0) := by
  by_cases hz : z=1
  · subst z
    have hx : x=0 := by nlinarith [sq_nonneg x,sq_nonneg y]
    have hy : y=0 := by nlinarith [sq_nonneg x,sq_nonneg y]
    subst x; subst y
    fin_cases a <;> fin_cases b <;> norm_num [column,dot]
  · have hd : 1-z≠0 := sub_ne_zero.mpr (Ne.symm hz)
    fin_cases a <;> fin_cases b <;> constructor <;> simp [dot,column,hz] <;>
      field_simp <;> first | linear_combination x*h | linear_combination y*h |
        linear_combination -x^2*h | linear_combination -y^2*h | linear_combination -(x*y)*h

theorem frame_spec {p : RationalMomentumHeight.Q4} (hn : dot p p=0) (hp : p≠0) (a b : Fin 2) :
    frame p a 0=0 ∧ dot p (frame p a)=0 ∧
      dot (frame p a) (frame p b) = -(if a=b then 1 else 0) := by
  have he : p 0≠0 := by
    have hreal : liftQ p ≠ 0 := by
      intro hz
      apply hp; funext i
      have hzi : (p i : ℝ) = 0 := congrFun hz i
      change p i=0
      exact_mod_cast hzi
    have hh := PhysicalPolarizationCompleteness.null_time_ne_zero (liftQ p)
      (by rw [dot_cast,hn]; norm_num) hreal
    change (p 0 : ℝ)≠0 at hh
    exact_mod_cast hh
  have hs := spatial (unit hn he) a b
  refine ⟨?_,?_,hs.2⟩
  · simp only [frame,column]; split <;> split <;> rfl
  · have k := hs.1
    change dot ![1,p 1/p 0,p 2/p 0,p 3/p 0] (frame p a)=0 at k
    simp [dot] at k
    unfold dot
    linear_combination (norm := field_simp [he] <;> ring) (p 0)*k

theorem physicalBasis {n : ℕ} (p : Fin n → RationalMomentumHeight.Q4) (hn : ∀ j, dot (p j) (p j)=0)
    (hp : ∀ j, p j≠0) :
    TreeInclusiveBasis.PhysicalBasis (fun j => liftQ (p j))
      (fun j a => liftQ (frame (p j) a)) := by
  intro j
  constructor
  · intro a; rw [dot_cast,(frame_spec (hn j) (hp j) a a).2.1]; norm_num
  · intro a b; rw [dot_cast,(frame_spec (hn j) (hp j) a b).2.2]
    split <;> norm_num

theorem frame_bounded {p : RationalMomentumHeight.Q4} (hn : dot p p=0) (hp : p≠0) (a : Fin 2) (i : Fin 4) :
    |frame p a i| ≤ 1 := by
  obtain ⟨ht,_,hd⟩ := frame_spec hn hp a a
  simp [dot,ht] at hd
  have hsq : (frame p a i)^2 ≤ 1 := by
    fin_cases i
    · simp [ht]
    · change (frame p a 1)^2 ≤ 1
      nlinarith [sq_nonneg (frame p a 2),sq_nonneg (frame p a 3)]
    · change (frame p a 2)^2 ≤ 1
      nlinarith [sq_nonneg (frame p a 1),sq_nonneg (frame p a 3)]
    · change (frame p a 3)^2 ≤ 1
      nlinarith [sq_nonneg (frame p a 1),sq_nonneg (frame p a 2)]
  nlinarith [sq_abs (frame p a i),abs_nonneg (frame p a i)]


open RationalScalarHeight in
set_option maxHeartbeats 1000000 in
theorem frame_height {L : ℕ} {p : RationalMomentumHeight.Q4} (hp : Height L p) (a : Fin 2) :
    Height (6*L+2) (frame p a) := by
  let H := 2^L
  let U := H*H
  let V := (U*U)*(2*U)
  have hu : 1≤U := by change 0<U; dsimp [U,H]; positivity
  have hv : 1≤V := by change 0<V; dsimp [V,U,H]; positivity
  have hcoord (i : Fin 4) : Bound H (p i) := by
    obtain ⟨h,k⟩ := hp i
    exact ⟨by exact_mod_cast h,k⟩
  have hdir (i : Fin 4) : Bound U (p i/p 0) := RationalScalarHeight.div (hcoord i) (hcoord 0)
  have hden : Bound (2*U) (1-p 3/p 0) := by
    simpa using RationalScalarHeight.sub (one_bound 1 (by decide)) (hdir 3)
  have hprod (i j : Fin 4) : Bound V ((p i/p 0)*(p j/p 0)/(1-p 3/p 0)) :=
    RationalScalarHeight.div (RationalScalarHeight.mul (hdir i) (hdir j)) hden
  have hd (i : Fin 4) : Bound (2*V) (1-(p i/p 0)*(p i/p 0)/(1-p 3/p 0)) := by
    simpa using RationalScalarHeight.sub (one_bound 1 (by decide)) (hprod i i)
  have hoff : Bound (2*V) (-(p 1/p 0)*(p 2/p 0)/(1-p 3/p 0)) := by
    simpa only [neg_mul,neg_div] using mono (RationalScalarHeight.neg (hprod 1 2)) (show V≤2*V by omega)
  have hl (i : Fin 4) : Bound (2*V) (p i/p 0) := by
    apply mono (hdir i)
    dsimp [V]
    nlinarith [Nat.one_le_pow 2 U hu, Nat.one_le_pow 3 U hu]
  have h0 := zero_bound (2*V) (by omega)
  have h1 := one_bound (2*V) (by omega)
  have hvv : 2*V = 2^(6*L+2) := by
    dsimp [V,U,H]
    rw [pow_add, Nat.mul_comm 6 L, pow_mul]
    ring
  intro i
  have hr : Bound (2*V) (frame p a i) := by
    unfold frame column
    split <;> split <;> fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;> first | exact h0 | exact h1 | exact hd 1 | exact hd 2 | exact hoff | exact hl 1 | exact hl 2
  rw [hvv] at hr
  exact ⟨by exact_mod_cast hr.1,hr.2⟩

#print axioms frame_spec
#print axioms physicalBasis
#print axioms frame_height

end Color.RationalPolarizationFrame
