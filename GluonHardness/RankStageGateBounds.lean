import GluonHardness.RankArrayProgram
import GluonHardness.TransformGateValues

/-! Depth and peak magnitude for the actual dense scalar gates of one rank.
The 32-component Lorentz/color sums add only fixed depth. -/
noncomputable section
namespace Color.RankStageGateBounds
open TransformGateBounds ColoredArrayConvolution ColoredTransformTable
open VertexArrayProgram SeparableTreeVertices RankArrayProgram
variable {q m : ℕ}

def Safe (b d : ℕ) (t : ArrayRun Wire q m) := TableBound ((2 : ℝ)^b) d t.result

theorem promote {b c d e : ℕ} {t : ArrayRun Wire q m} (h : Safe b d t)
    (hc : b≤c) (he : d≤e) : Safe c e t :=
  fun x => mono (h x) (pow_le_pow_right₀ (by norm_num) hc) he

theorem sum_safe {b d : ℕ} {s t : ArrayRun Wire q m} (hs : Safe b d s) (ht : Safe b d t) :
    Safe (b+1) (d+1) (point (·+·) s t) := by
  intro x
  rw [show (point (·+·) s t).result=(zip (·+·) m s.result t.result).result from rfl,read_zip]
  simpa [pow_succ,mul_two] using add_bound (hs x) (ht x)

theorem product_safe {b c d : ℕ} {s t : ArrayRun Wire q m} (hs : Safe b d s) (ht : Safe c d t) :
    Safe (b+c) (d+1) (point (·*·) s t) := by
  intro x
  rw [show (point (·*·) s t).result=(zip (·*·) m s.result t.result).result from rfl,read_zip,pow_add]
  exact mul_bound (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)) (hs x) (ht x)

theorem convolution_safe {b d : ℕ} {s t : ArrayRun Wire q m} (hs : Safe b d s) (ht : Safe b d t) :
    Safe (4*m+2*b+1) (d+3*m+2) (convolve s t) := by
  have h := convolution_bound s.result t.result (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=b)) hs ht
  intro x
  apply mono (h x) _ (le_refl _)
  have hm : ((m+1 : ℕ) : ℝ) ≤ (2:ℝ)^(m+1) := by exact_mod_cast (Nat.lt_two_pow_self (n:=m+1)).le
  calc
    _ ≤ (2:ℝ)^m * 2^(m+1) * (2^m*2^b)^2 := by gcongr
    _ = _ := by
      rw [← pow_add,←pow_add,←pow_mul,←pow_add]
      congr 1; omega

theorem addAll_safe {b d : ℕ} (l : List (ArrayRun Wire q m)) (h : ∀ t∈l, Safe b d t) :
    Safe (b+l.length) (d+l.length) (addAll l) := by
  induction l with
  | nil =>
    intro x
    simp only [addAll,input,read_tabulate,List.length_nil,Nat.add_zero]
    change |(0:ℝ)|≤_ ∧ |(0:ℝ)|≤_ ∧ 0≤d
    simp
  | cons a l ih =>
    have ht := ih (fun t ht => h t (by simp [ht]))
    exact sum_safe (promote (h a (by simp)) (Nat.le_add_right ..) (Nat.le_add_right ..)) ht

theorem sigma_safe {b d : ℕ} (f : Component → ArrayRun Wire q m) (h : ∀ i,Safe b d (f i)) :
    Safe (b+12) (d+12) (sigma f) := by
  have inner (a : Fin 8) := addAll_safe (List.ofFn fun μ : Fin 4 => f (a,μ))
    (b:=b) (d:=d) (by simp only [List.mem_ofFn]; rintro u ⟨i,rfl⟩; exact h _)
  simp only [List.length_ofFn] at inner
  have outer := addAll_safe (List.ofFn fun a : Fin 8 => addAll (List.ofFn fun μ : Fin 4 => f (a,μ)))
    (b:=b+4) (d:=d+4) (by simp only [List.mem_ofFn]; rintro u ⟨i,rfl⟩; exact inner i)
  simpa [sigma,Nat.add_assoc] using outer

structure Inputs (w : Coefficients Wire q m) (J : Component → Table Wire q m) (b d : ℕ) : Prop where
  current : ∀ i, Safe b d (input (J i))
  left : ∀ o i j, Safe b d (input (w.left o i j))
  right : ∀ o i j, Safe b d (input (w.right o i j))
  four : ∀ o i j k, Safe b d (input (w.four o i j k))

theorem cubic_safe {w : Coefficients Wire q m} {J : Component → Table Wire q m} {b d : ℕ}
    (h : Inputs w J b d) (o : Component) :
    Safe (4*m+4*b+26) (d+3*m+28) (cubic w J o) := by
  have left (i j : Component) := convolution_safe (product_safe (h.left o i j) (h.current i))
    (promote (h.current j) (show b≤b+b by omega) (show d≤d+1 by omega))
  have right (i j : Component) := convolution_safe
    (promote (h.current i) (show b≤b+b by omega) (show d≤d+1 by omega))
    (product_safe (h.right o i j) (h.current j))
  exact promote (sigma_safe _ (fun i => sigma_safe _ (fun j => sum_safe (left i j) (right i j))))
    (by omega) (by omega)

theorem quartic_safe {w : Coefficients Wire q m} {J : Component → Table Wire q m} {b d : ℕ}
    (h : Inputs w J b d) (o : Component) :
    Safe (12*m+5*b+39) (d+6*m+41) (quartic w J o) := by
  have ab (i j : Component) := convolution_safe (h.current i) (h.current j)
  have abc (i j k : Component) := convolution_safe (ab i j)
    (promote (h.current k) (show b≤4*m+2*b+1 by omega) (show d≤d+3*m+2 by omega))
  have term (i j k : Component) := product_safe
    (promote (h.four o i j k) (le_refl _) (show d≤d+3*m+2+3*m+2 by omega)) (abc i j k)
  exact promote (sigma_safe _ (fun i => sigma_safe _ (fun j => sigma_safe _ (term i j))))
    (by omega) (by omega)

theorem numerator_safe {w : Data Wire q m} {J : Bank (Table Wire q m)} {b d : ℕ}
    (h : Inputs w.weights (get J) b d)
    (hh : Bounded (2^b) d w.half) (hs : Bounded (2^b) d w.sixth) (o : Component) :
    Safe (12*m+6*b+40) (d+6*m+43) (numerator w J o) := by
  have cst (s : Wire) (hs : Bounded (2^b) d s) : Safe b d (constant (q:=q) (m:=m) s) := by
    intro x; simpa [constant,input,read_tabulate] using hs
  have c := product_safe (promote (cst _ hh) (le_refl _) (show d≤d+3*m+28 by omega)) (cubic_safe h o)
  have t := product_safe (promote (cst _ hs) (le_refl _) (show d≤d+6*m+41 by omega)) (quartic_safe h o)
  exact promote (sum_safe (promote c (show b+(4*m+4*b+26)≤b+(12*m+5*b+39) by omega)
    (show d+3*m+28+1≤d+6*m+41+1 by omega)) t) (by omega) (by omega)

theorem update_safe {w : Data Wire q m} {J : Bank (Table Wire q m)} {b d : ℕ}
    (h : Inputs w.weights (get J) b d)
    (hh : Bounded (2^b) d w.half) (hs : Bounded (2^b) d w.sixth)
    (hp : Safe b d (input w.propagator)) (rank : ℕ) (o : Component) :
    Safe (12*m+7*b+40) (d+6*m+44) (update w rank J o) := by
  have hn := numerator_safe h hh hs o
  have hz := product_safe (promote hp (le_refl _) (show d≤d+6*m+43 by omega)) hn
  intro x
  simp only [update,read_tabulate]
  split
  · exact mono (hz x) (pow_le_pow_right₀ (by norm_num) (by omega)) (by omega)
  · exact mono (h.current o x) (pow_le_pow_right₀ (by norm_num) (by omega)) (by omega)
end Color.RankStageGateBounds
