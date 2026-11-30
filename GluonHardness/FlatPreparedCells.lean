import GluonHardness.FlatInputAddress
import Complexity.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite

namespace Color.FlatPreparedCells
open Turing.MultiTapeTM BinaryScatteringPreparation BinaryVertexWeights
open FourGluonSeed SeparableTreeVertices RankTableStack BoundedPhysicalScalars
open SourceCountingReduction RationalInterpolationRuntime PreparedPhysicalEvaluator
open ColoredTransformTable ColoredArrayConvolution RankArrayProgram BinaryQuadraticRounding
set_option maxHeartbeats 5200000

abbrev Args := FlatInputAddress.Args × (ℕ × ℕ)
abbrev enc := encPair FlatInputAddress.enc (encPair encUnary encUnary)

def cell (i : Input) (x : Args) : ℤ :=
  let p := x.1.1
  let m := FlatInputAddress.flags x.1.2
  let b := x.2.1
  (clip b x.2.2 (match i with
    | .zero => 0
    | .half => nearest b (1,2)
    | .sixth => nearest b (1,6)
    | .propagator => nearest b (reciprocal p m)
    | .current o => nearest b (FlatInputAddress.singleton o x.1)
    | .left o i j => approximate b (cubic p m o i j)
    | .right o i j => approximate b (cubic p m o j i)
    | .contact o i j k => approximate b (quarticPair o i j k))).raw

theorem cell_time (i : Input) : ComputableInPolyTime (cell i) enc encIntBin := by
  have hx := ComputableInPolyTime.fst FlatInputAddress.enc (encPair encUnary encUnary)
  have hm := FlatInputAddress.flags_time.comp hx.snd'
  have hmom := hx.fst'.prod hm
  have hb : ComputableInPolyTime (fun x : Args => x.2.1) enc encUnary := by fun_prop
  have hB : ComputableInPolyTime (fun x : Args => x.2.2) enc encUnary := by fun_prop
  have hr := reciprocal_polytime.comp hmom
  have hc (o i j : Component) := cubic_polytime.comp (hmom.prod (.const ((o,i),j)))
  unfold cell; dsimp only; apply PhysicalCellRuntime.clip_time hb hB
  cases i with
  | zero => exact .const 0
  | half => exact nearest_polytime.comp (hb.prod (.const (1,2)))
  | sixth => exact nearest_polytime.comp (hb.prod (.const (1,6)))
  | propagator => have h := nearest_polytime.comp (hb.prod hr); exact h
  | current o => have h := nearest_polytime.comp (hb.prod ((FlatInputAddress.singleton_time o).comp hx)); exact h
  | left o i j => have h := approximate_polytime.comp (hb.prod (hc o i j)); exact h
  | right o i j => have h := approximate_polytime.comp (hb.prod (hc o j i)); exact h
  | contact o i j k => have h := approximate_polytime.comp (hb.prod (ComputableInPolyTime.const (quarticPair o i j k))); exact h

theorem cell_correct {n : ℕ} (p : Momenta) (w : ColoredArrayConvolution.Word 16 n) (b B : ℕ) (i : Input) :
    let D := BoundedRegisterEvaluator.inputs B (prepared b n p)
    cell i ((p,n,(PhysicalRadixAddress.index n w).val),b,B)=
      (read n (load D D.singleton i) w).raw := by
  cases i <;> simp only [cell,load,BoundedRegisterEvaluator.inputs,BoundedRegisterEvaluator.table,prepared,
    read_tabulate,read_cached,get_make,BoundedRegisterEvaluator.clamp,rounded,roundedPair,
    FlatInputAddress.flags_correct,FlatInputAddress.singleton_correct] <;> rfl

abbrev Key := Fin 8 × Quad
def input (k : Key) : Input :=
  let (((o,i),j),l) := k.2
  match k.1.val with
  | 0 => .zero | 1 => .half | 2 => .sixth | 3 => .propagator | 4 => .current o
  | 5 => .left o i j | 6 => .right o i j | _ => .contact o i j l

def key : Input → Key
  | .zero => (0,default) | .half => (1,default) | .sixth => (2,default) | .propagator => (3,default)
  | .current o => (4,((o,default),default),default)
  | .left o i j => (5,((o,i),j),default)
  | .right o i j => (6,((o,i),j),default)
  | .contact o i j l => (7,((o,i),j),l)

theorem input_key (i : Input) : input (key i)=i := by cases i <;> rfl

noncomputable abbrev queryEnc := encPair enc (encFinite Key)
def query (x : Args × Key) := cell (input x.2) x.1

theorem query_time : ComputableInPolyTime query queryEnc encIntBin := by
  apply ComputableInPolyTime.finite_cases (ComputableInPolyTime.snd enc (encFinite Key))
    (branch:=fun k x => cell (input k) x.1)
  intro k; exact (cell_time _).comp (.fst _ _)

noncomputable def size (n L b B : ℕ) := 8*(n*(54*L+135))+32*n+8*(b+B+1)+Nat.card Key+10

theorem query_size {n L} (p : Fin n → RationalMomentumHeight.Q4)
    (hp : ∀ i,RationalMomentumHeight.Height L (p i)) (a : Fin (17^n)) (b B : ℕ) (k : Key) :
    (queryEnc (((encoded p,n,a.val),b,B),k)).length≤size n L b B := by
  have h := BinaryPreparationCost.momenta_size p hp
  have ha := PhysicalRadixAddress.index_bits a
  have hk := length_encFinite_lt k
  simp only [size,queryEnc,enc,FlatInputAddress.enc,FlatInputAddress.addrEnc,length_encPair,encUnary_apply,List.length_replicate]
  omega

end Color.FlatPreparedCells
