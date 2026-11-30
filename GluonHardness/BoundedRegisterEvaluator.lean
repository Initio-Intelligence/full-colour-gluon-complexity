import GluonHardness.BoundedPhysicalScalars
import GluonHardness.PreparedPhysicalEvaluator
import GluonHardness.PhysicalRankRegisterMachine

namespace Color.BoundedRegisterEvaluator
open FourGluonSeed SeparableTreeVertices InclusiveArrayAmplitude PhysicalRankArray
open ColoredArrayConvolution ColoredTransformTable RankArrayProgram RankGateRelations
open RankFixedPointError PhysicalRankStageCertificate TransformGateBounds PhysicalCircuitHistory
open RationalPolarizationFrame PreparedPhysicalEvaluator BinaryScatteringPreparation
open BalancedInclusiveReadout DyadicCircuitEvaluation
set_option maxHeartbeats 1500000
variable {q n b B D : ℕ}
abbrev Scalar (b B : ℕ) := BoundedPhysicalScalars.Word b B

def clamp (B : ℕ) (z : Fixed b) : Scalar b B := BoundedPhysicalScalars.clip b B z.raw

def table (B : ℕ) (x : Table (Fixed b) q n) :=
  tabulate q n fun w => clamp B (read n x w)

def inputs (B : ℕ) (d : Data (Fixed b) q n) : Data (Scalar b B) q n where
  weights := {left o i j := table B (d.weights.left o i j),right o i j := table B (d.weights.right o i j),
              four o i j k := table B (d.weights.four o i j k)}
  half := clamp B d.half
  sixth := clamp B d.sixth
  propagator := table B d.propagator
  singleton := make fun i => table B (get d.singleton i)

theorem inputs_rel {a : Data (Fixed b) q n} {v : Data Wire q n}
    (h : Environment (Accurate b D (2^B)) a v a.singleton v.singleton) :
    Environment (BoundedPhysicalScalars.Good b B D) (inputs B a) v (inputs B a).singleton v.singleton := by
  constructor
  · intro i x; simp only [inputs,get_make,table,read_tabulate]; exact BoundedPhysicalScalars.clip_good (h.current i x)
  · intro o i j x; simp only [inputs,table,read_tabulate]; exact BoundedPhysicalScalars.clip_good (h.left o i j x)
  · intro o i j x; simp only [inputs,table,read_tabulate]; exact BoundedPhysicalScalars.clip_good (h.right o i j x)
  · intro o i j k x; simp only [inputs,table,read_tabulate]; exact BoundedPhysicalScalars.clip_good (h.four o i j k x)
  · exact BoundedPhysicalScalars.clip_good h.half
  · exact BoundedPhysicalScalars.clip_good h.sixth
  · intro x; simp only [inputs,table,read_tabulate]; exact BoundedPhysicalScalars.clip_good (h.propagator x)

def run (a : Data (Scalar b B) 16 n) (wave : (Fin n → Fin 16) → Fin 4 → Scalar b B)
    (r : Fin n) : Scalar b B :=
  let bank := RankTableStack.rootBank a (n-3)
  states 16 n fun c => square (contraction (wave c) (fun i => read n (get bank ((state (c r)).2,i)) (rootWord r c)))

theorem run_eq (a : Data (Scalar b B) 16 n) (wave : (Fin n → Fin 16) → Fin 4 → Scalar b B) (r : Fin n) :
    run a wave r=RoundedPhysicalEvaluator.scalarRun a wave r (fun c => (state c).2) := by
  simp only [run,RankTableStack.root_bank,RoundedPhysicalEvaluator.scalarRun]

def evaluate (n L k : ℕ) (p : Momenta) (r : Fin n) :=
  let b := RoundedPhysicalEvaluator.precision n L k
  let B := outputBits n L
  run (inputs B (prepared b n p)) (fun c i => clamp B (external b p r c i)) r

theorem accuracy {n L k : ℕ} (p : Fin n → RationalMomentumHeight.Q4) (hp : ∀ i,RationalMomentumHeight.Height L (p i))
    (hnul : ∀ i,RationalMomentumHeight.dot (p i) (p i)=0) (hnz : ∀ i,p i≠0) (root : Fin n) (hn : 3≤n) :
    |decode (RoundedPhysicalEvaluator.precision n L k) (evaluate n L k (encoded p) root).raw -
      TreeInclusiveObservable.squaredNorm (fun i => liftQ (p i)) (pols p) root|≤1/2^k := by
  let B := outputBits n L
  let D := outputDepth n
  let b := RoundedPhysicalEvaluator.precision n L k
  have hM : (2:ℝ)≤2^B := by
    have h : 1≤B := by unfold B outputBits; omega
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h
  have hb : tolerance b (2^B) D≤1/2^k := by
    simpa [b,B,D,tolerance,RoundedPhysicalEvaluator.precision] using guard_bits (outputBits n L) (outputDepth n) k 0
  have hg := hb.trans (show 1/(2:ℝ)^k≤1 from (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  have h := RoundedPhysicalEvaluator.output_relation (BoundedPhysicalScalars.compatible hM hg)
    (fun i => liftQ (p i)) (pols p) (inputs B (prepared b n (encoded p)))
    (fun c i => clamp B (external b (encoded p) root c i)) root
    (inputs_rel (prepared_rel b D hM p)) (fun c i => BoundedPhysicalScalars.clip_good
      (literal_accurate hM (rounded_error b (frameEntry_correct p root (state (c root)).1 i))))
  have cert := certified_output p hp (pols p) (fun i j μ => by
    change |((frame (p i) j μ : ℚ):ℝ)|≤1
    exact_mod_cast frame_bounded (hnul i) (hnz i) j μ) root hn
  unfold evaluate; rw [run_eq,←cert.1]
  exact (h.2 cert.2.2.1 cert.2.2.2).trans ((tolerance_mono b hM cert.2.2.2).trans hb)

end Color.BoundedRegisterEvaluator
