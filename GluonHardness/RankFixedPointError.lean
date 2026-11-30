import GluonHardness.PhysicalInclusiveCircuit
import GluonHardness.DyadicCircuitEvaluation

namespace Color.RankFixedPointError
open TransformGateBounds RankGateRelations DyadicCircuitEvaluation
structure Fixed (b : ℕ) where raw : ℤ
instance {b : ℕ} : Zero (Fixed b) := ⟨⟨0⟩⟩
instance {b : ℕ} : Add (Fixed b) := ⟨fun a c => ⟨a.raw+c.raw⟩⟩
instance {b : ℕ} : Sub (Fixed b) := ⟨fun a c => ⟨a.raw-c.raw⟩⟩
instance {b : ℕ} : Mul (Fixed b) := ⟨fun a c => ⟨(a.raw*c.raw)/(2^b)⟩⟩

noncomputable def tolerance (b : ℕ) (M : ℝ) (t : ℕ) := (1/(2:ℝ)^b)*(2*M+4)^(t+1)

def Accurate (b D : ℕ) (M : ℝ) (z : Fixed b) (x : Wire) : Prop :=
  |x.value|≤x.peak ∧ (x.peak≤M → x.depth≤D → |decode b z.raw-x.value|≤tolerance b M x.depth)

theorem tolerance_mono (b : ℕ) {M : ℝ} (hM : 2≤M) {d e : ℕ} (h : d≤e) :
    tolerance b M d≤tolerance b M e := by
  unfold tolerance
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.add_le_add_right h 1)) (by positivity)

theorem literal_accurate {b D : ℕ} {M : ℝ} (hM : 2≤M) {z : Fixed b} {v : ℝ}
    (h : |decode b z.raw-v|≤1/2^b) : Accurate b D M z (literal v) := by
  refine ⟨le_rfl,fun _ _ => h.trans ?_⟩
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))

private theorem binary_accurate {b D : ℕ} {M : ℝ} (hM : 2≤M) (guard : tolerance b M D≤1)
    {a c : Fixed b} {x y : Wire} (ha : Accurate b D M a x) (hc : Accurate b D M c y)
    (op : Gate Bool) (f : ℝ → ℝ → ℝ) (z : Fixed b)
    (hz : z.raw=op.fixed b (fun i => if i then c.raw else a.raw))
    (hv : f x.value y.value=op.exact (fun i => if i then y.value else x.value)) :
    Accurate b D M z (gate f x y) := by
  refine ⟨le_max_left ..,fun hp hd => ?_⟩
  let t := max x.depth y.depth
  have ht : t+1≤D := hd
  have hpeak : max x.peak y.peak≤M := (le_max_right ..).trans hp
  have hx := (le_max_left ..).trans hpeak
  have hy := (le_max_right ..).trans hpeak
  have dx : x.depth≤t := le_max_left ..
  have dy : y.depth≤t := le_max_right ..
  have htD : t≤D := by omega
  have err := gate_error (b:=b) (x:=fun i : Bool => if i then y.value else x.value)
    (z:=fun i => if i then c.raw else a.raw) (e:=tolerance b M t) hM
    (by unfold tolerance; positivity) ((tolerance_mono b hM htD).trans guard)
    (by intro i; cases i <;> simp only [Bool.false_eq_true,if_false,if_true] <;> first
        | exact ha.1.trans hx | exact hc.1.trans hy)
    (by intro i; cases i <;> simp only [Bool.false_eq_true,if_false,if_true] <;> first
        | exact (ha.2 hx (dx.trans htD)).trans (tolerance_mono b hM dx)
        | exact (hc.2 hy (dy.trans htD)).trans (tolerance_mono b hM dy)) op
  change |decode b z.raw-f x.value y.value|≤tolerance b M (t+1)
  rw [hz,hv]
  apply err.trans
  have hdelta : 1/(2:ℝ)^b≤tolerance b M t :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
  have he : 0≤tolerance b M t := by unfold tolerance; positivity
  rw [show tolerance b M (t+1)=tolerance b M t*(2*M+4) by unfold tolerance; rw [pow_succ]; ring]
  nlinarith

theorem compatible {b D : ℕ} {M : ℝ} (hM : 2≤M) (guard : tolerance b M D≤1) :
    Compatible (Accurate b D M) where
  zero := literal_accurate hM (by change |decode b 0-(0:ℝ)|≤1/2^b; simp [decode])
  add ha hc := binary_accurate hM guard ha hc (.add false true) (·+·) _ rfl rfl
  mul ha hc := binary_accurate hM guard ha hc (.mul false true) (·*·) _ rfl rfl
  sub ha hc := binary_accurate hM guard ha hc (.sub false true) (·-·) _ rfl rfl

end Color.RankFixedPointError
