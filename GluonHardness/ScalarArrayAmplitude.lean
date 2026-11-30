import GluonHardness.RankArrayBaseChange
import GluonHardness.InclusiveArrayAmplitude

/-! Scalar extension of the amplitude program. Momentum weights, denominators
and symmetry factors are prepared from the real input. External waves may be
in an arbitrary coefficient algebra. -/
noncomputable section
namespace Color.ScalarArrayAmplitude
open FourGluonSeed PhysicalRankArray ColoredTransformTable ColoredArrayConvolution ColoredRankedConvolution
open VertexArrayProgram RankArrayProgram RankArrayBaseChange InclusiveArrayAmplitude SeparableTreeVertices
variable {R S : Type} [CommRing R] [CommRing S] {n q : ℕ}

abbrev Wave (R : Type) (q n : ℕ) := Fin n → Option (Fin q) → Fin 4 → R

def changeTable (f : R →+* S) (t : Table R q n) : Table S q n :=
  tabulate q n fun x => f (read n t x)

def external (d : Legs q n) (w : Wave R q n) (x : Word q n) (o : Component) : R :=
  if h : (support x).card=1 then
    let i := (support x).min' (Finset.card_pos.mp (by omega))
    if o.1=col d x i then w i (x i) o.2 else 0
  else 0

def program (ι : ℝ →+* R) (d : Legs q n) (w : Wave R q n) : Data R q n where
  weights := {
    left := fun o i j => changeTable ι ((data d).weights.left o i j)
    right := fun o i j => changeTable ι ((data d).weights.right o i j)
    four := fun o i j k => changeTable ι ((data d).weights.four o i j k) }
  half := ι (data d).half
  sixth := ι (data d).sixth
  propagator := changeTable ι (data d).propagator
  singleton := make fun o => tabulate q n fun x => external d w x o

def scalar (ι : ℝ →+* R) (d : Legs q n) (w : Wave R q n) (r : Fin n) (a : Fin n → Fin q) : R :=
  let out := (amputate (program ι d w) (n-3)).result
  let ε := w r (some (a r))
  let J := fun μ => read n (get out (d.color r (some (a r)),μ)) (rootWord r a)
  ε 0*J 0-ε 1*J 1-ε 2*J 2-ε 3*J 3

theorem program_related (f : R →+* S) (ι : ℝ →+* R) (κ : ℝ →+* S) (hc : ∀ a,f (ι a)=κ a)
    (d : Legs q n) (u : Wave R q n) (v : Wave S q n) (hw : ∀ i j μ,f (u i j μ)=v i j μ) :
    Related f (program ι d u) (program κ d v) := by
  have maps (t : Table ℝ q n) : Maps f (changeTable ι t) (changeTable κ t) := by
    intro x; simp [changeTable,hc]
  refine ⟨fun _ _ _ => maps _,fun _ _ _ => maps _,fun _ _ _ _ => maps _,hc _,hc _,maps _,?_⟩
  intro o x
  simp only [program,get_make,read_tabulate,external]
  split <;> first | simp | split <;> simp [hw]

theorem scalar_map (f : R →+* S) (ι : ℝ →+* R) (κ : ℝ →+* S) (hc : ∀ a,f (ι a)=κ a)
    (d : Legs q n) (u : Wave R q n) (v : Wave S q n) (hw : ∀ i j μ,f (u i j μ)=v i j μ)
    (r : Fin n) (a : Fin n → Fin q) :
    f (scalar ι d u r a)=scalar κ d v r a := by
  have h := program_related f ι κ hc d u v hw
  have b (o : Component) := amputate_map f h (n-3) o (rootWord r a)
  simp only [scalar,map_sub,map_mul,hw,b]

theorem real_program (d : Legs q n) (w : Wave ℝ q n) :
    program (RingHom.id ℝ) d w = data {d with wave:=w} := by
  have h (t : Table ℝ q n) : changeTable (RingHom.id ℝ) t=t := by
    apply read_injective n
    funext x; simp [changeTable]
  simp only [program,h,RingHom.id_apply,data]
  rfl

theorem scalar_real (d : Legs q n) (w : Wave ℝ q n) (hn : 3≤n) (r : Fin n) (a : Fin n → Fin q) :
    -(Complex.I^(n-3)) * ((scalar (RingHom.id ℝ) d w r a : ℝ) : ℂ) =
      TreeAmplitudeModel.amplitude d.p (fun i => w i (some (a i))) (fun i => d.color i (some (a i))) r := by
  unfold scalar
  rw [real_program]
  exact entry_exact {d with wave:=w} hn r a

end Color.ScalarArrayAmplitude
