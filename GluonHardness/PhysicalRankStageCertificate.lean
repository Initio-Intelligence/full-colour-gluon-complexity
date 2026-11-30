import GluonHardness.PhysicalRankMagnitudes
import GluonHardness.RankStageGateBounds

/-! A certificate for every actual rank, with temporary bounds independent of
earlier cancellations. At a rank boundary the input is the previously proved
physical current. Re-annotating it changes only the measurement origin. -/
noncomputable section
namespace Color.PhysicalRankStageCertificate
open FourGluonSeed TreeVertexBounds RationalPolarizationFrame PhysicalTreeMagnitude
open ColoredTransformTable ColoredArrayConvolution ColoredRankedConvolution
open RankArrayProgram VertexArrayProgram RankStageGateBounds TransformGateBounds TransformGateValues
open PhysicalRankArray PhysicalRankMagnitudes SeparableTreeVertices
variable {q n : ℕ}

def annotateCoeffs (w : Coefficients ℝ q n) : Coefficients Wire q n where
  left o i j := annotate (w.left o i j)
  right o i j := annotate (w.right o i j)
  four o i j k := annotate (w.four o i j k)

def annotateBank (b : Bank (Table ℝ q n)) : Bank (Table Wire q n) := make fun i => annotate (get b i)
def annotateData (d : Data ℝ q n) : Data Wire q n where
  weights := annotateCoeffs d.weights
  half := literal d.half
  sixth := literal d.sixth
  propagator := annotate d.propagator
  singleton := annotateBank d.singleton

theorem literal_safe (a : Table ℝ q n) {b : ℕ} (ha : ∀ x,|read n a x|≤2^b) :
    Safe b 0 (input (annotate a)) := by
  intro x; simpa [annotate,input,literal,Bounded] using ha x

def inputBits (n L : ℕ) := currentBits n L + (17+n+L+8*n*L)

theorem input_estimates {L : ℕ} (p : Fin n → Mom) (hp : ∀ i,RationalMomentumHeight.Height L (p i))
    (d : Legs q n) (hd : d.p=fun i => liftQ (p i)) (he : ∀ i j,VectorBound (d.wave i j) 1) (t : ℕ) :
    Inputs (annotateData (data d)).weights (get (annotateBank (iterate (data d) t).result)) (inputBits n L) 0 := by
  let K := inputBits n L
  have hab : (2:ℝ)^(11+n+L)≤2^K := by
    apply pow_le_pow_right₀ (by norm_num); dsimp [K,inputBits]; omega
  have hct : (2:ℝ)^17≤2^K := by
    apply pow_le_pow_right₀ (by norm_num); dsimp [K,inputBits]; omega
  constructor
  · intro i
    simp only [annotateBank,get_make]
    apply literal_safe
    intro x
    exact (rank_reset p hp d hd he t x i).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right ..))
  · intro o i j
    apply literal_safe
    intro x
    simp only [data,VertexArraySemantics.weights,read_tabulate,hd]
    exact (coefficient_bounds p hp (support x) o i j i).1.trans hab
  · intro o i j
    apply literal_safe
    intro x
    simp only [data,VertexArraySemantics.weights,read_tabulate,hd]
    exact (coefficient_bounds p hp (support x) o i j i).2.1.trans hab
  · intro o i j k
    apply literal_safe
    intro x
    simp only [data,VertexArraySemantics.weights,read_tabulate]
    exact (coefficient_bounds p hp (support x) o i j k).2.2.trans hct

theorem stage_bounds {L : ℕ} (p : Fin n → Mom) (hp : ∀ i,RationalMomentumHeight.Height L (p i))
    (d : Legs q n) (hd : d.p=fun i => liftQ (p i)) (he : ∀ i j,VectorBound (d.wave i j) 1)
    (t : ℕ) (o : Component) :
    Safe (12*n+7*inputBits n L+40) (6*n+44)
      (update (annotateData (data d)) (t+2) (annotateBank (iterate (data d) t).result) o) := by
  have h := input_estimates p hp d hd he t
  have hM : (1:ℝ)≤2^inputBits n L := one_le_pow₀ (by norm_num)
  have cst (z : ℝ) (hz : |z|≤1) : Bounded (2^inputBits n L) 0 (literal z) :=
    ⟨hz.trans hM,hz.trans hM,by rfl⟩
  have prop : Safe (inputBits n L) 0 (input (annotate (data d).propagator)) := by
    apply literal_safe
    intro x
    simp only [data,read_tabulate,hd]
    exact (input_bounds p hp (support x)).2.trans (pow_le_pow_right₀ (by norm_num) (by unfold inputBits; omega))
  simpa only [Nat.zero_add] using update_safe h (cst _ (by norm_num [data]))
    (cst _ (by norm_num [data])) prop (t+2) o

private theorem sigma_values (f : Component → ArrayRun Wire q n) (a : Component → ArrayRun ℝ q n)
    (h : ∀ i, Matches (f i).result (a i).result) : Matches (sigma f).result (sigma a).result := by
  have fold {ι : Type} (l : List ι) (g : ι → ArrayRun Wire q n) (b : ι → ArrayRun ℝ q n)
      (hh : ∀ i,Matches (g i).result (b i).result) :
      Matches (addAll (l.map g)).result (addAll (l.map b)).result := by
    induction l with
    | nil =>
      intro x; simp [addAll,input]; rfl
    | cons i l ih => exact zip_matches (hh i) ih (·+·)
  have fin {m : ℕ} (g : Fin m → ArrayRun Wire q n) (b : Fin m → ArrayRun ℝ q n)
      (hh : ∀ i,Matches (g i).result (b i).result) :
      Matches (addAll (List.ofFn g)).result (addAll (List.ofFn b)).result := by
    simpa only [List.ofFn_eq_map] using fold (List.finRange m) g b hh
  exact fin _ _ (fun i => fin _ _ (fun j => h (i,j)))

theorem numerator_values (d : Data ℝ q n) (J : Bank (Table ℝ q n)) (o : Component) :
    Matches (numerator (annotateData d) (annotateBank J) o).result (numerator d J o).result := by
  have jval (i : Component) : Matches (get (annotateBank J) i) (get J i) := by
    simpa [annotateBank] using literal_matches (get J i)
  have cc (s : ℝ) : Matches (constant (q:=q) (m:=n) (literal s)).result (constant s).result := by
    intro x; simp [constant,input,literal]
  apply zip_matches _ _ (·+·)
  · apply zip_matches (cc _) _ (·*·)
    apply sigma_values
    intro i; apply sigma_values; intro j
    apply zip_matches _ _ (·+·)
    · exact convolution_matches (zip_matches (literal_matches _) (jval i) (·*·)) (jval j)
    · exact convolution_matches (jval i) (zip_matches (literal_matches _) (jval j) (·*·))
  · apply zip_matches (cc _) _ (·*·)
    apply sigma_values
    intro i; apply sigma_values; intro j; apply sigma_values; intro k
    exact zip_matches (literal_matches _) (convolution_matches
      (convolution_matches (jval i) (jval j)) (jval k)) (·*·)

theorem update_values (d : Data ℝ q n) (J : Bank (Table ℝ q n)) (k : ℕ) (o : Component) :
    Matches (update (annotateData d) k (annotateBank J) o).result (update d k J o).result := by
  intro x
  simp only [update,read_tabulate]
  split
  · exact zip_matches (literal_matches d.propagator) (numerator_values d J o) (·*·) x
  · simp only [annotateBank,get_make,annotate,read_tabulate,literal]

end Color.PhysicalRankStageCertificate
