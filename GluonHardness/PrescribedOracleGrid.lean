import GluonHardness.ActualPhysicalRecovery
import GluonHardness.ActualPrimalEvaluatorSemantics
import GluonHardness.PrimalQueryRuntime
import GluonHardness.EncodedQueryFamilySemantics

namespace SourceCountingReduction.PrescribedOracleGrid
open Turing.MultiTapeTM RationalInterpolationRuntime GaussianInterpolationRuntime
open EncodedParentHierarchy Color ActualPrimalEvaluatorSemantics
open SharedPhysicalQueryRuntime
set_option maxHeartbeats 1800000
attribute [local irreducible] ActualGridRecovery.recover EncodedQueryFamily.grid
abbrev Input := (List Nat × List Nat) × Nat
abbrev inputEnc := encPair (encPair ParentCoordinateRuntime.parentEncoding ParentCoordinateRuntime.parentEncoding) encUnary

def params (x : Input) : EncodedQueryFamily.GridInput :=
  let n := x.1.1.length
  ((x.1,n),(x.2+EncodedPrimalQueries.softGuard n,x.2+EncodedPrimalQueries.oracleGuard n))

def queries (x : Input) := EncodedQueryFamily.grid (params x)

def reconstruct (x : Input) (replies : List (List Fraction)) :=
  let u := params x
  ActualGridRecovery.recover ((u.1.1,(u.1.2,u.2.1)),replies)

def run (f : SharedPhysicalQuery.Query → Fraction) (x : Input) :=
  reconstruct x ((queries x).map (List.map f))

attribute [local fun_prop] PrimalQueryRuntime.softGuard_polytime PrimalQueryRuntime.oracleGuard_polytime
  QueryFamilyRuntime.grid_polytime ActualGridRecoveryRuntime.recover_polytime

@[fun_prop] theorem params_time : ComputableInPolyTime params inputEnc QueryFamilyRuntime.gridEncoding := by
  unfold params; fun_prop

@[fun_prop] theorem queries_time : ComputableInPolyTime queries inputEnc (encList (encList queryEncoding)) :=
  QueryFamilyRuntime.grid_polytime.comp params_time

@[fun_prop] theorem reconstruct_time : ComputableInPolyTime
    (fun t : Input × List (List Fraction) => reconstruct t.1 t.2)
    (encPair inputEnc (encList (encList fractionEncoding))) gaussianEncoding := by
  unfold reconstruct; fun_prop

attribute [local irreducible] queries reconstruct params

theorem run_time (f : SharedPhysicalQuery.Query → Fraction)
    (hf : ComputableInPolyTime f queryEncoding fractionEncoding) :
    ComputableInPolyTime (run f) inputEnc gaussianEncoding := by
  unfold run
  have hrows := ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.map (ComputableTidilyInPolyTime.map hf.tidy))
  have hid : ComputableInPolyTime (fun x : Input => x) inputEnc inputEnc := by fun_prop
  apply (reconstruct_time.comp (hid.prod (hrows.comp queries_time))).of_enc_eq
  intro x; rfl

def input (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n L : ℕ) : Input :=
  ((parentList pz n,parentList pw n),L)

theorem run_spec (f : SharedPhysicalQuery.Query → Fraction) (hf : Correct f)
    (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n L : ℕ) :
    GaussianRecoveryRuntime.Valid (run f (input pz pw n L)) ∧
    ‖complexValue (run f (input pz pw n L))-
      Matrix.trace (AngularCurrentLimit.selectedEvolution pz pw FourGluonSeed.seed n)‖≤(1/2:ℝ)^L := by
  let k := L+EncodedPrimalQueries.softGuard n
  let p := L+EncodedPrimalQueries.oracleGuard n
  let q := EncodedQueryRecovery.query pz pw n k p
  have hk : L+SeedPhysicalRecovery.softGuard n≤k := by simp [k,EncodedPrimalQueriesSemantics.softGuard_eq]
  have hp : L+SeedOracleRecovery.oracleGuard n≤p := by simp [p,EncodedPrimalQueriesSemantics.oracleGuard_eq]
  have hq i a := EncodedQueryRecovery.query_correct pz pw n L k p hk i a
  have he i a := correct_any_basis f hf (q i a) n (EncodedPhysicalQuery.compile_length _) (hq i a).1 _ (hq i a).2.2.1
  have hlen : (parentList pz n).length=n := List.length_ofFn
  have hparams : params (input pz pw n L)=(((parentList pz n,parentList pw n),n),(k,p)) := by
    simp only [input,params,hlen,k,p]
  have hrun : run f (input pz pw n L)=ActualGridRecovery.recover
      (((parentList pz n,parentList pw n),(n,k)),List.ofFn (fun i => List.ofFn (fun a => f (q i a)))) := by
    simp only [run,reconstruct,queries,hparams,EncodedQueryFamilySemantics.grid_eq,List.map_ofFn,Function.comp_def,q]
  rw [hrun]
  refine ⟨ActualGridRecovery.recover_valid pz pw n k _ (fun i a => (he i a).1),?_⟩
  apply ActualPhysicalRecovery.oracle_error pz pw n L k p hk hp _ (fun i a => (he i a).1)
  intro i a; simpa only [q,EncodedQueryRecovery.value,(hq i a).2.2.2] using (he i a).2

end SourceCountingReduction.PrescribedOracleGrid
