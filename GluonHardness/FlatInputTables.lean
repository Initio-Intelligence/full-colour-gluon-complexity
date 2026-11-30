import GluonHardness.FlatPreparedCells
namespace Color.FlatInputTables
open Turing.MultiTapeTM FourGluonSeed SeparableTreeVertices RankTableStack
open BoundedPhysicalScalars RankArrayProgram BinaryScatteringPreparation PreparedPhysicalEvaluator
open FlatPreparedCells FlatPhysicalConvolution PhysicalRadixAddress BoundedRegisterEvaluator
open SourceCountingReduction RationalInterpolationRuntime BinaryQuadraticRounding
set_option maxHeartbeats 1500000
variable {n b B : ℕ}

def block (p : Momenta) (n b B : ℕ) (i : Input) : Block n (Word b B) :=
  Vector.ofFn fun a =>
    let z := query (((p,n,a.val),b,B),key i)
    ⟨z,by
      have h := cell_correct p ((index n).symm a) b B i
      simp only [Equiv.apply_symm_apply] at h
      dsimp only [z,query]; rw [input_key,h]; exact Word.bounded _⟩

theorem block_correct (p : Momenta) (n b B : ℕ) (i : Input) :
    let D := inputs B (prepared b n p)
    block p n b B i=pack (load D D.singleton i) := by
  apply Vector.ext; intro j hj
  apply (show ∀ u v : Word b B, u.raw=v.raw → u=v by rintro ⟨u,hu⟩ ⟨v,hv⟩ rfl; rfl)
  simpa only [block,pack,Vector.getElem_ofFn,query,input_key,Equiv.apply_symm_apply] using
    cell_correct p ((index n).symm ⟨j,hj⟩) b B i

def blocks : List Input :=
  [.zero,.half,.sixth,.propagator] ++ components.map .current ++
    components.flatMap (fun o => components.flatMap (fun i => components.flatMap
      (fun j => [.left o i j,.right o i j] ++ components.map (.contact o i j))))

theorem mem_blocks (i : Input) : i ∈ blocks := by
  cases i <;> simp [blocks,List.mem_flatMap,List.mem_map,all_components]

/-- Charge the native cell computation, iteration of its binary counter,
and writing the cell to its addressed block. -/
noncomputable def cost (t : ℕ → ℕ) (p : Momenta) (n b B : ℕ) :=
  (blocks.map (fun i => ∑ a : Fin (17^n), (t (queryEnc (((p,n,a.val),b,B),key i)).length+
    PhysicalCellBitCost.transfer n b B+5*n+Nat.card Key+1))).sum

theorem tables_bound (t : ℕ → ℕ) (hm : Monotone t) {n L} (p : Fin n → RationalMomentumHeight.Q4)
    (hp : ∀ i,RationalMomentumHeight.Height L (p i)) (b B : ℕ) :
    cost t (encoded p) n b B≤blocks.length*(17^n*(t (size n L b B)+
      PhysicalCellBitCost.transfer n b B+5*n+Nat.card Key+1)) := by
  have hcell (i : Input) (a : Fin (17^n)) := hm (query_size p hp a b B (key i))
  have hblock (i : Input) := Finset.sum_le_sum (s:=Finset.univ) (fun a _ =>
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (hcell i a) (PhysicalCellBitCost.transfer n b B)) (5*n)) (Nat.card Key)) 1)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hblock
  unfold cost
  generalize blocks = xs
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,List.length_nil,Nat.zero_mul,le_refl]
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.succ_mul xs.length,Nat.add_comm (xs.length*_)]
    exact Nat.add_le_add (hblock i) ih

abbrev WaveArgs := ((Momenta×ℕ)×(ℕ×ℕ))×(ℕ×ℕ)
abbrev waveEnc := encPair (encPair (encPair momsEnc encUnary) (encPair encUnary encUnary)) (encPair encUnary encUnary)
def waveCell (x : WaveArgs) := (clip x.2.1 x.2.2 (nearest x.2.1
    (frameEntry x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2))).raw
theorem wave_time : ComputableInPolyTime waveCell waveEnc encIntBin := by
  have f : ComputableInPolyTime (fun x : WaveArgs => (((x.1.1,x.1.2.1),x.1.2.2))) waveEnc
      (encPair (encPair (encPair momsEnc encUnary) encUnary) encUnary) := by fun_prop
  have hb : ComputableInPolyTime (fun x : WaveArgs => x.2.1) waveEnc encUnary := by fun_prop
  have hB : ComputableInPolyTime (fun x : WaveArgs => x.2.2) waveEnc encUnary := by fun_prop
  have he := frameEntry_polytime.comp f
  have hr := nearest_polytime.comp (hb.prod he)
  have h := PhysicalCellRuntime.clip_time hb hB hr
  exact h

def wave (p : Momenta) (b B : ℕ) (r : Fin n) (h : Fin 2) (μ : Fin 4) : Word b B :=
  clip b B (nearest b (frameEntry p r h μ))
theorem wave_correct (p : Momenta) (b B : ℕ) (r : Fin n) (c : Fin n → Fin 16) (μ : Fin 4) :
    wave p b B r (InclusiveArrayAmplitude.state (c r)).1 μ=clamp B (external b p r c μ) := rfl
theorem wave_raw (p : Momenta) (b B : ℕ) (r : Fin n) (h : Fin 2) (μ : Fin 4) :
    (wave p b B r h μ).raw=waveCell (((p,r.val),(h.val,μ.val)),b,B) := rfl

theorem wave_size {n L} (p : Fin n → RationalMomentumHeight.Q4)
    (hp : ∀ i,RationalMomentumHeight.Height L (p i)) (r : Fin n) (h : Fin 2) (i : Fin 4) (b B : ℕ) :
    (waveEnc ((((encoded p),r.val),(h.val,i.val)),b,B)).length≤
      8*(n*(54*L+135))+8*(n+b+B+5) := by
  have hm := BinaryPreparationCost.momenta_size p hp
  have hr := r.isLt; have hh := h.isLt; have hi := i.isLt
  simp only [waveEnc,length_encPair,encUnary_apply,List.length_replicate]; omega

end Color.FlatInputTables
