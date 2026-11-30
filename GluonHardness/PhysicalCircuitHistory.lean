import GluonHardness.RankGateRelations
import GluonHardness.BalancedInclusiveReadout

/-! Compose the rank circuits without resetting the preceding wires. Their
exact values, maximum intermediate values and accumulated depths are tracked
through the physical amplitude readout. -/
noncomputable section
namespace Color.PhysicalCircuitHistory
set_option maxHeartbeats 1400000
open FourGluonSeed TreeVertexBounds RationalPolarizationFrame PhysicalTreeMagnitude
open ColoredTransformTable ColoredArrayConvolution RankArrayProgram VertexArrayProgram
open RankStageGateBounds TransformGateBounds TransformGateValues PhysicalRankStageCertificate
open PhysicalRankArray PhysicalRankMagnitudes SeparableTreeVertices RankGateRelations
variable {q n : ℕ}

def History (M : ℝ) (D : ℕ) (a b : Wire) :=
  a.value=b.value ∧ a.peak≤max M b.peak ∧ a.depth≤D+b.depth

theorem refl_history (M : ℝ) (D : ℕ) (a : Wire) : History M D a a :=
  ⟨rfl,le_max_right ..,Nat.le_add_left ..⟩

theorem gate_history {M D a b c e} (f : ℝ → ℝ → ℝ) (ha : History M D a b) (hc : History M D c e) :
    History M D (gate f a c) (gate f b e) := by
  rcases ha with ⟨ha,hap,had⟩; rcases hc with ⟨hc,hcp,hcd⟩
  simp only [History,gate,ha,hc,true_and]
  constructor
  · have le₁ : max M b.peak≤max M (max |f b.value e.value| (max b.peak e.peak)) :=
      max_le_max_left _ ((le_max_left ..).trans (le_max_right ..))
    have le₂ : max M e.peak≤max M (max |f b.value e.value| (max b.peak e.peak)) :=
      max_le_max_left _ ((le_max_right ..).trans (le_max_right ..))
    exact max_le ((le_max_left ..).trans (le_max_right ..)) (max_le (hap.trans le₁) (hcp.trans le₂))
  · omega

theorem compatible (M : ℝ) (D : ℕ) : Compatible (History M D) :=
  ⟨refl_history _ _ _,gate_history _,gate_history _,gate_history _⟩

def Certified (M : ℝ) (D : ℕ) (a : Wire) (v : ℝ) :=
  a.value=v ∧ Bounded M D a

theorem certified_input {M D a v} (h : Certified M D a v) : History M D a (literal v) :=
  ⟨h.1,h.2.2.1.trans (le_max_left ..),by simpa [literal] using h.2.2.2⟩

theorem compose {M D d a b v} (h : History M D a b) (hb : Bounded M d b) (hv : b.value=v) :
    Certified M (D+d) a v := ⟨h.1.trans hv,h.1 ▸ hb.1,h.2.1.trans (max_le (le_refl _) hb.2.1),
      h.2.2.trans (Nat.add_le_add_left hb.2.2 _)⟩

def BankCert (M : ℝ) (D : ℕ) (w : Bank (Table Wire q n)) (a : Bank (Table ℝ q n)) :=
  ∀ o x,Certified M D (read n (get w o) x) (read n (get a o) x)

theorem environment (d : Data ℝ q n) {M D w a} (hw : BankCert M D w a) :
    Environment (History M D) (annotateData d) (annotateData d) w (annotateBank a) where
  current i x := by
    simpa [annotateBank,annotate] using certified_input (hw i x)
  left _ _ _ _ := refl_history ..
  right _ _ _ _ := refl_history ..
  four _ _ _ _ _ := refl_history ..
  half := refl_history ..
  sixth := refl_history ..
  propagator _ := refl_history ..

def stageBits (n L : ℕ) := 12*n+7*inputBits n L+40
def layers (n : ℕ) := 6*n+44

theorem ranks {L : ℕ} (p : Fin n → Mom) (hp : ∀ i,RationalMomentumHeight.Height L (p i))
    (d : Legs q n) (hd : d.p=fun i => liftQ (p i)) (he : ∀ i j,VectorBound (d.wave i j) 1) (t : ℕ) :
    BankCert (2^stageBits n L) (t*layers n)
      (iterate (annotateData (data d)) t).result (iterate (data d) t).result := by
  induction t with
  | zero =>
    intro o x
    have h := (input_estimates p hp d hd he 0).current o x
    change Bounded _ 0 (read n (get (annotateBank _) o) x) at h
    simp only [annotateBank,get_make,annotate,read_tabulate] at h
    change Certified _ _ (read n (get (annotateBank _) o) x) _
    simp only [annotateBank,get_make,annotate,read_tabulate]
    refine ⟨rfl,mono h ?_ (by omega)⟩
    apply pow_le_pow_right₀ (by norm_num); unfold stageBits; omega
  | succ t ih =>
    intro o x
    simp only [iterate,materialize,get_make,Nat.succ_mul]
    exact compose (update_rel (compatible ..) (environment (data d) ih) (t+2) o x)
      (stage_bounds p hp d hd he t o x) (update_values (data d) _ (t+2) o x)

theorem root {L : ℕ} (p : Fin n → Mom) (hp : ∀ i,RationalMomentumHeight.Height L (p i))
    (d : Legs q n) (hd : d.p=fun i => liftQ (p i)) (he : ∀ i j,VectorBound (d.wave i j) 1) (t : ℕ) :
    BankCert (2^stageBits n L) ((t+1)*layers n)
      (amputate (annotateData (data d)) t).result (amputate (data d) t).result := by
  have ih := ranks p hp d hd he t
  have h := input_estimates p hp d hd he t
  have half (z : ℝ) (hz : |z|≤1) : Bounded (2^inputBits n L) 0 (literal z) := by
    have hm : (1:ℝ)≤2^inputBits n L := one_le_pow₀ (by norm_num)
    exact ⟨hz.trans hm,hz.trans hm,by rfl⟩
  intro o x
  have hs := numerator_safe h (w:=annotateData (data d)) (half _ (by norm_num [data]))
    (half _ (by norm_num [data])) o
  have hb : Bounded (2^stageBits n L) (layers n) _ := mono (hs x)
    (pow_le_pow_right₀ (by norm_num) (by unfold stageBits; omega)) (by unfold layers; omega)
  simp only [amputate,materialize,get_make,Nat.succ_mul]
  exact compose (numerator_rel (compatible ..) (environment (data d) ih) o x) hb (numerator_values (data d) _ o x)

end Color.PhysicalCircuitHistory
