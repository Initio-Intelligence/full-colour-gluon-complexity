import GluonHardness.FlatResourceParameters
import GluonHardness.FlatInputTables
import GluonHardness.FlatDigitReadout
import GluonHardness.FlatRankSchedule

noncomputable section
namespace Color.FlatNativeRoutines
open Turing.MultiTapeTM SourceCountingReduction RationalInterpolationRuntime GaussianRecoveryRuntime
open PhysicalCellRuntime PhysicalCellBitCost
set_option maxHeartbeats 3500000

inductive Operation
  | widths | passes | commands | inputCell | wave | pointer | arithmetic | localCell | readPlan | leaf | plus | output
  deriving DecidableEq

instance : Fintype Operation where
  elems := {.passes,.commands,.widths,.inputCell,.wave,.pointer,.arithmetic,.localCell,.readPlan,.leaf,.plus,.output}
  complete i := by cases i <;> decide

structure Routine where
  source : Type
  target : Type
  input : source ↪ List Bool
  output : target ↪ List Bool
  run : source → target

def routine (g : ℚ) : Operation → Routine
  | .widths => ⟨_,_,FlatResourceParameters.enc,FlatResourceParameters.pairEnc,
      fun x => FlatResourceParameters.widths x.1 x.2.1 x.2.2⟩
  | .passes => ⟨_,_,encUnary,FlatPassSchedule.listEnc,FlatPassSchedule.code⟩
  | .commands => ⟨_,_,FlatRankSchedule.selectEnc,FlatRankSchedule.seqEnc,FlatRankSchedule.commands⟩
  | .inputCell => ⟨_,_,FlatPreparedCells.queryEnc,encIntBin,FlatPreparedCells.query⟩
  | .wave => ⟨_,_,FlatInputTables.waveEnc,encIntBin,FlatInputTables.waveCell⟩
  | .pointer => ⟨_,_,reqEnc,readsEnc,requests⟩
  | .arithmetic => ⟨_,_,argEnc,encIntBin,arith⟩
  | .localCell => ⟨_,_,FlatRegisterCosts.enc,encIntBin,FlatRegisterCosts.localCell⟩
  | .readPlan => ⟨_,_,FlatReadoutAddress.enc,FlatReadoutAddress.planEnc,FlatReadoutAddress.plan⟩
  | .leaf => ⟨_,_,FlatReadoutCost.valueEnc,encIntBin,FlatReadoutCost.leafValue⟩
  | .plus => ⟨_,_,FlatDigitReadout.plusEnc,encIntBin,FlatDigitReadout.plusCell⟩
  | .output => ⟨_,_,FlatRationalOutput.enc,fractionEncoding,FlatRationalOutput.output g⟩

theorem routine_time (g : ℚ) (i : Operation) :
    ComputableInPolyTime (routine g i).run (routine g i).input (routine g i).output := by
  cases i with
  | widths => exact FlatResourceParameters.widths_time
  | passes => exact FlatPassSchedule.code_time
  | commands => exact FlatRankSchedule.commands_time
  | inputCell => exact FlatPreparedCells.query_time
  | wave => exact FlatInputTables.wave_time
  | pointer => exact request_time
  | arithmetic => exact arithmetic_time
  | localCell => exact FlatRegisterCosts.local_time
  | readPlan => exact FlatReadoutAddress.plan_time
  | leaf => exact FlatReadoutCost.leaf_time
  | plus => exact FlatDigitReadout.plus_time
  | output => exact FlatRationalOutput.output_time g

def Supports (T : ℕ → ℕ) (f : Routine) : Prop :=
  ∃ t s : ℕ → ℕ, ComputableInTimeAndSpaceOfLength f.run f.input f.output t s ∧
    (∀ i,t i≤T i ∧ s i≤T i) ∧ ∀ a,(f.output (f.run a)).length≤T (f.input a).length

/-- One increasing polynomial pays the time and work tapes of every local
machine, independently of the multiplicity and the requested precision. -/
theorem common_clock (g : ℚ) :
    ∃ T : ℕ → ℕ, Monotone T ∧ Cslib.PolynomiallyBounded T ∧ ∀ i, Supports T (routine g i) := by
  classical
  have each (i : Operation) : ∃ C d, Supports (fun s => C*(s+1)^d) (routine g i) := by
    obtain ⟨t,s,ht,hs,hm⟩ := routine_time g i
    obtain ⟨C,d,h⟩ := Cslib.polynomiallyBounded_iff_le.mp (ht.add hs)
    obtain ⟨E,e,ho⟩ := (routine_time g i).polyBounded_length.exists_le
    have H₁ (j : ℕ) : C*(j+1)^d≤(C+E)*(j+1)^max d e := by gcongr <;> omega
    have H₂ (j : ℕ) : E*(j+1)^e≤(C+E)*(j+1)^max d e := by gcongr <;> omega
    refine ⟨C+E,max d e,t,s,hm,?_,fun a => (ho a).trans (H₂ _)⟩
    exact fun j => ⟨((Nat.le_add_right _ _).trans (h j)).trans (H₁ _),((Nat.le_add_left _ _).trans (h j)).trans (H₁ _)⟩
  choose c d h using each
  let C := Finset.univ.sup c
  let D := Finset.univ.sup d
  refine ⟨fun s => C*(s+1)^D,fun _ _ h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _),
    by fun_prop,?_⟩
  intro i
  obtain ⟨t,s,hm,h,ho⟩ := h i
  have h₁ : c i≤C := Finset.le_sup (Finset.mem_univ i)
  have h₂ : d i≤D := Finset.le_sup (Finset.mem_univ i)
  have h₃ (j : ℕ) : c i*(j+1)^d i≤C*(j+1)^D := by gcongr
  exact ⟨t,s,hm,fun j => ⟨((h j).1).trans (h₃ j),((h j).2).trans (h₃ j)⟩,fun a => (ho a).trans (h₃ _)⟩

end Color.FlatNativeRoutines
