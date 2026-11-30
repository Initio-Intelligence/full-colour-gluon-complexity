import GluonHardness.RankFixedPointError
import GluonHardness.BinaryQuadraticRounding

namespace Color.BoundedPhysicalScalars
open RankFixedPointError RankGateRelations TransformGateBounds DyadicCircuitEvaluation
open Turing.MultiTapeTM
set_option maxHeartbeats 1000000

def limit (b B : ℕ) : ℤ := 2^(b+B)

/-- Every stored word is a signed integer with b fractional bits. -/
structure Word (b B : ℕ) where
  raw : ℤ
  bounded : |raw|≤limit b B

def clip (b B : ℕ) (z : ℤ) : Word b B :=
  ⟨max (-(limit b B)) (min (limit b B) z),by
    have hp : 0≤limit b B := by unfold limit; positivity
    rw [abs_le]; exact ⟨le_max_left ..,max_le (by omega) (min_le_left ..)⟩⟩

instance {b B} : Zero (Word b B) := ⟨clip b B 0⟩
instance {b B} : Add (Word b B) := ⟨fun x y => clip b B (x.raw+y.raw)⟩
instance {b B} : Sub (Word b B) := ⟨fun x y => clip b B (x.raw-y.raw)⟩
instance {b B} : Mul (Word b B) := ⟨fun x y => clip b B ((x.raw*y.raw)/2^b)⟩
def asFixed {b B} (x : Word b B) : Fixed b := ⟨x.raw⟩

theorem word_bits {b B} (x : Word b B) : (encIntBin x.raw).length≤b+B+2 := by
  rw [length_encIntBin]
  have h : x.raw.natAbs≤2^(b+B) := by exact_mod_cast (show (x.raw.natAbs:ℤ)≤2^(b+B) by rw [Int.natCast_natAbs]; exact x.bounded)
  have hp : 0<2^(b+B) := pow_pos (by decide) _
  have hh : x.raw.natAbs.size≤b+B+1 := Nat.size_le.mpr (by rw [pow_succ]; omega)
  omega

theorem clip_error (b B : ℕ) (z : ℤ) {x : ℝ} (hx : |x|≤2^B) :
    |decode b (clip b B z).raw-x|≤|decode b z-x| := by
  have hl : decode b (limit b B)=2^B := by simp [decode,limit,pow_add]
  have hneg : decode b (-(limit b B))=-(2:ℝ)^B := by rw [←hl]; simp [decode,neg_div]
  have mono : Monotone (decode b) := by intro a c h; unfold decode; gcongr
  have hh := abs_le.mp hx
  by_cases hup : limit b B≤z
  · have hh' : x≤decode b (limit b B) := hl ▸ hh.2
    have h := mono hup
    have hp : 0≤limit b B := by unfold limit; positivity
    simp only [clip,min_eq_left hup,max_eq_right (show -(limit b B)≤limit b B by omega)]
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]; linarith
  · by_cases hlo : z≤ -(limit b B)
    · have hh' : decode b (-(limit b B))≤x := hneg ▸ hh.1
      have h := mono hlo
      simp only [clip,min_eq_right (by omega : z≤limit b B),max_eq_left hlo]
      rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]; linarith
    · simp only [clip,min_eq_right (by omega : z≤limit b B),max_eq_right (by omega : -(limit b B)≤z)]; rfl

def Good (b B D : ℕ) (w : Word b B) (x : Wire) :=
  Accurate b D (2^B) (asFixed w) x

theorem clip_good {b B D : ℕ} {z : Fixed b} {w : Wire}
    (h : Accurate b D (2^B) z w) : Good b B D (clip b B z.raw) w := by
  exact ⟨h.1,fun hp hd => (clip_error _ _ _ (h.1.trans hp)).trans (h.2 hp hd)⟩

theorem compatible {b B D : ℕ} (hM : (2:ℝ)≤2^B) (hg : tolerance b (2^B) D≤1) :
    Compatible (Good b B D) where
  zero := clip_good (z:=0) (RankFixedPointError.compatible hM hg).zero
  add {a x c y} ha hc := clip_good (z:=asFixed a+asFixed c) ((RankFixedPointError.compatible hM hg).add ha hc)
  sub {a x c y} ha hc := clip_good (z:=asFixed a-asFixed c) ((RankFixedPointError.compatible hM hg).sub ha hc)
  mul {a x c y} ha hc := clip_good (z:=asFixed a*asFixed c) ((RankFixedPointError.compatible hM hg).mul ha hc)

theorem clip_polytime : ComputableInPolyTime (fun t : (ℕ×ℕ)×ℤ => (clip t.1.1 t.1.2 t.2).raw)
    (encPair (encPair encUnary encUnary) encIntBin) encIntBin := by
  unfold clip limit; simp only [max_def,min_def]; fun_prop

end Color.BoundedPhysicalScalars
