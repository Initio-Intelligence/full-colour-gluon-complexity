import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Binary fixed-point evaluation of a layered circuit. Every multiplication
uses integer Euclidean division, including on negative operands. -/
namespace DyadicCircuitEvaluation

inductive Gate (ι : Type*)
  | copy (i : ι)
  | neg (i : ι)
  | add (i j : ι)
  | sub (i j : ι)
  | mul (i j : ι)
  | zero

def Gate.exact {ι : Type*} (x : ι → ℝ) : Gate ι → ℝ
  | .copy i => x i
  | .neg i => -x i
  | .add i j => x i+x j
  | .sub i j => x i-x j
  | .mul i j => x i*x j
  | .zero => 0

def Gate.fixed {ι : Type*} (b : ℕ) (x : ι → ℤ) : Gate ι → ℤ
  | .copy i => x i
  | .neg i => -x i
  | .add i j => x i+x j
  | .sub i j => x i-x j
  | .mul i j => (x i*x j)/(2^b)
  | .zero => 0

noncomputable def decode (b : ℕ) (z : ℤ) : ℝ := z / 2^b

noncomputable def encode (b : ℕ) (x : ℝ) : ℤ := ⌊x*2^b⌋

theorem encode_error (b : ℕ) (x : ℝ) :
    |decode b (encode b x)-x|≤1/2^b := by
  have H : (0:ℝ)<2^b := by positivity
  have h := Int.floor_le (x*2^b)
  have k := Int.lt_floor_add_one (x*2^b)
  unfold encode decode
  rw [abs_le]
  constructor
  · field_simp; rw [mul_comm (2^b) x]; linarith
  · field_simp; linarith

private theorem integer_mul_error (b : ℕ) (a c : ℤ) :
    |decode b ((a*c)/(2^b)) - decode b a*decode b c|≤1/2^b := by
  have he : (0:ℤ)<2^b := by positivity
  have hh := Int.emod_add_mul_ediv (a*c) (2^b)
  have hp := Int.emod_nonneg (a*c) he.ne'
  have hl := Int.emod_lt_of_pos (a*c) he
  have hr : (↑((a*c)%(2^b:ℤ)) : ℝ) + 2^b*(↑((a*c)/(2^b:ℤ)) : ℝ) = (a:ℝ)*c := by exact_mod_cast hh
  have hpos : (0:ℝ)<2^b := by positivity
  have hrep : decode b ((a*c)/(2^b)) - decode b a*decode b c =
      -(↑((a*c)%(2^b:ℤ)) : ℝ)/(2^b*2^b) := by
    unfold decode; field_simp
    linarith
  rw [hrep,abs_div,abs_neg,abs_of_nonneg (by exact_mod_cast hp),abs_of_pos (mul_pos hpos hpos)]
  apply (div_le_div_iff₀ (mul_pos hpos hpos) hpos).mpr
  have hle : (↑((a*c)%(2^b:ℤ)) : ℝ) ≤ 2^b := by exact_mod_cast hl.le
  nlinarith [mul_le_mul_of_nonneg_right hle hpos.le]

private theorem product_error {x y a c M e : ℝ} (hx : |x|≤M) (hy : |y|≤M)
    (ha : |a-x|≤e) (hc : |c-y|≤e) (he : 0≤e) :
    |a*c-x*y| ≤ 2*M*e+e*e := by
  have hM := (abs_nonneg _).trans hx
  have h : a*c-x*y = (a-x)*y + x*(c-y) + (a-x)*(c-y) := by ring
  rw [h]
  calc
    _ ≤ (|(a-x)*y|+|x*(c-y)|)+|(a-x)*(c-y)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ e*M+M*e+e*e := by
      simp only [abs_mul]
      gcongr
    _ = _ := by ring

theorem gate_error {ι : Type*} {b : ℕ} {x : ι → ℝ} {z : ι → ℤ} {M e : ℝ}
    (hM : 2≤M) (he : 0≤e) (he1 : e≤1) (hx : ∀ i,|x i|≤M)
    (hz : ∀ i,|decode b (z i)-x i|≤e) (g : Gate ι) :
    |decode b (g.fixed b z)-g.exact x| ≤ (2*M+1)*e+1/2^b := by
  have hme : 2*e ≤ (2*M+1)*e+1/2^b := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hM) he,show (0:ℝ)≤1/2^b by positivity]
  cases g with
  | zero => simpa only [Gate.fixed,Gate.exact,decode,Int.cast_zero,zero_div,sub_zero,abs_zero] using ((show 0≤2*e by linarith).trans hme)
  | copy i => exact (hz i).trans (by linarith)
  | neg i =>
    have h : decode b (-z i)- -x i = -(decode b (z i)-x i) := by simp [decode]; ring
    simpa only [Gate.fixed,Gate.exact,h,abs_neg] using (hz i).trans (show e≤_ by linarith)
  | add i j =>
    have h : decode b (z i+z j)-(x i+x j) =
        (decode b (z i)-x i)+(decode b (z j)-x j) := by simp [decode,add_div]; ring
    simp only [Gate.fixed,Gate.exact,h]
    exact (abs_add_le _ _).trans ((add_le_add (hz i) (hz j)).trans (by linarith))
  | sub i j =>
    have h : decode b (z i-z j)-(x i-x j) =
        (decode b (z i)-x i)-(decode b (z j)-x j) := by simp [decode,sub_div]; ring
    simp only [Gate.fixed,Gate.exact,h]
    exact (abs_sub _ _).trans ((add_le_add (hz i) (hz j)).trans (by linarith))
  | mul i j =>
    have h := abs_sub_le (decode b (z i*z j/2^b)) (decode b (z i)*decode b (z j)) (x i*x j)
    exact h.trans ((add_le_add (integer_mul_error b _ _)
      (product_error (hx i) (hx j) (hz i) (hz j) he)).trans (by nlinarith [mul_le_mul_of_nonneg_left he1 he]))

def evaluate {ι : Type*} (b : ℕ) (z : ι → ℤ) (g : ℕ → ι → Gate ι) : ℕ → ι → ℤ
  | 0 => z
  | t+1 => fun i => (g t i).fixed b (evaluate b z g t)

def exact {ι : Type*} (x : ι → ℝ) (g : ℕ → ι → Gate ι) : ℕ → ι → ℝ
  | 0 => x
  | t+1 => fun i => (g t i).exact (exact x g t)

theorem circuit_error {ι : Type*} (b d : ℕ) (M : ℝ) (hM : 2≤M) (x : ι → ℝ)
    (z : ι → ℤ) (g : ℕ → ι → Gate ι)
    (hz : ∀ i, |decode b (z i)-x i|≤1/2^b)
    (hx : ∀ t≤d,∀ i,|exact x g t i|≤M)
    (hguard : (1/(2:ℝ)^b)*(2*M+4)^(d+1)≤1) :
    ∀ t≤d,∀ i, |decode b (evaluate b z g t i)-exact x g t i|≤(1/2^b)*(2*M+4)^(t+1) := by
  have hA : 1≤2*M+4 := by linarith
  have hδ : (0:ℝ)≤1/2^b := by positivity
  intro t
  induction t with
  | zero =>
    intro _ i
    exact (hz i).trans (le_mul_of_one_le_right hδ (one_le_pow₀ hA))
  | succ t ih =>
    intro ht i
    have hk : t≤d := by omega
    let e := (1/(2:ℝ)^b)*(2*M+4)^(t+1)
    have he : 0≤e := mul_nonneg hδ (pow_nonneg (by linarith) _)
    have he1 : e≤1 := (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hA (show t+1≤d+1 by omega)) hδ).trans hguard
    apply (gate_error hM he he1 (hx t hk) (ih hk) (g t i)).trans
    have hle : 1/(2:ℝ)^b≤e := le_mul_of_one_le_right hδ (one_le_pow₀ hA)
    change _ ≤ (1/2^b)*(2*M+4)^((t+1)+1)
    rw [pow_succ,←mul_assoc (1/(2:ℝ)^b) ((2*M+4)^(t+1))]
    change (2*M+1)*e+1/2^b ≤ e*(2*M+4)
    nlinarith


def bits (B d k A : ℕ) := (B+3)*(d+1)+k+A

theorem guard_bits (B d k A : ℕ) :
    (1/(2:ℝ)^bits B d k A)*(2*2^B+4)^(d+1)≤1/2^(k+A) := by
  have hbase : 2*(2:ℝ)^B+4 ≤ 2^(B+3) := by
    rw [pow_add]; norm_num; nlinarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=B)]
  calc
    _ ≤ (1/(2:ℝ)^bits B d k A)*(2^(B+3))^(d+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) (by positivity)
    _ = _ := by
      rw [←pow_mul,show bits B d k A=(B+3)*(d+1)+(k+A) by unfold bits; omega,pow_add]
      field_simp

theorem output_relative {ι : Type*} (B d k A : ℕ) (hB : 1≤B) (x : ι → ℝ)
    (z : ι → ℤ) (g : ℕ → ι → Gate ι) (out : ι)
    (hz : ∀ i, |decode (bits B d k A) (z i)-x i|≤1/2^(bits B d k A))
    (hx : ∀ t≤d,∀ i, |exact x g t i|≤2^B) (hpos : 1/2^A≤exact x g d out) :
    |decode (bits B d k A) (evaluate (bits B d k A) z g d out)-exact x g d out| ≤
      (1/2^k)*exact x g d out := by
  have hM : (2:ℝ)≤2^B := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hB
  have hg := guard_bits B d k A
  have h1 : 1/(2:ℝ)^(k+A) ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  apply ((circuit_error _ d _ hM x z g hz hx (hg.trans h1) d le_rfl out).trans hg).trans
  rw [pow_add,show (1:ℝ)/(2^k*2^A)=(1/2^k)*(1/2^A) by field_simp]
  exact mul_le_mul_of_nonneg_left hpos (by positivity)

theorem word_bound {ι : Type*} (B d k A : ℕ) (hB : 1≤B) (x : ι → ℝ)
    (z : ι → ℤ) (g : ℕ → ι → Gate ι)
    (hz : ∀ i, |decode (bits B d k A) (z i)-x i|≤1/2^(bits B d k A))
    (hx : ∀ t≤d,∀ i, |exact x g t i|≤2^B) (t : ℕ) (ht : t≤d) (i : ι) :
    |evaluate (bits B d k A) z g t i| ≤ (2:ℤ)^(B+1+bits B d k A) := by
  let b := bits B d k A
  have hM : (2:ℝ)≤2^B := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hB
  have hg := guard_bits B d k A
  have h1 : 1/(2:ℝ)^(k+A) ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have guard := hg.trans h1
  have he := circuit_error b d _ hM x z g hz hx guard t ht i
  have hb : |decode b (evaluate b z g t i) - exact x g t i|≤1 := he.trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.add_le_add_right ht 1))
      (by positivity : 0≤1/(2:ℝ)^b)).trans guard)
  have tri := abs_add_le (decode b (evaluate b z g t i)-exact x g t i) (exact x g t i)
  rw [sub_add_cancel] at tri
  have hh := tri.trans (add_le_add hb (hx t ht i))
  rw [decode,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^b)] at hh
  have hz' := (div_le_iff₀ (by positivity : (0:ℝ)<2^b)).mp hh
  have lim : (1+(2:ℝ)^B)*2^b ≤ 2^(B+1+b) := by
    rw [pow_add (2:ℝ) (B+1) b,pow_succ]
    gcongr; linarith
  exact_mod_cast hz'.trans lim

#print axioms output_relative
#print axioms word_bound

end DyadicCircuitEvaluation
