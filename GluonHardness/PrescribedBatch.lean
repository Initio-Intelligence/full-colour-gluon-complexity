import GluonHardness.PrescribedOracleGrid
import GluonHardness.PrescribedCouplingPrecision
import GluonHardness.FixedCouplingPhysicalEvaluator
import GluonHardness.CoupledPrescribedMaps

namespace SourceCountingReduction.PrescribedBatch
open Turing.MultiTapeTM RationalInterpolationRuntime GaussianInterpolationRuntime
open PrescribedOracleGrid PrescribedCouplingPrecision EncodedParentHierarchy
open Color FixedCouplingPhysicalEvaluator SharedPhysicalQueryRuntime
set_option maxHeartbeats 1500000

def adjusted (c : ℕ) (x : Input) : Input := (x.1,guard c x.1.1.length x.2)
def batch (c : ℕ) (x : Input) := ((queries (adjusted c x)).map (List.map raise))
def multiplier (invScale : ℕ×ℕ → Fraction) (c : ℕ) (x : Input) :=
  invScale (x.1.1.length+2,(params (adjusted c x)).2.2+2)
def normalizeRows (s : Fraction) (rows : List (List Fraction)) :=
  rows.map (List.map (FixedCouplingPolynomial.multiply s))

abbrev Responses := List (List Fraction)
abbrev respEnc := encList (encList fractionEncoding)

def finish (invScale outScale : ℕ×ℕ → Fraction) (c : ℕ) (x : Input) (rows : Responses) :=
  let y := reconstruct (adjusted c x) (normalizeRows (multiplier invScale c x) rows)
  post outScale c x.1.1.length x.2 y

@[fun_prop] theorem adjusted_time (c : ℕ) : ComputableInPolyTime (adjusted c) inputEnc inputEnc := by
  unfold adjusted PrescribedCouplingPrecision.guard; fun_prop

theorem batch_time (c : ℕ) : ComputableInPolyTime (batch c) inputEnc (encList (encList queryEncoding)) :=
  (ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.map
    (ComputableTidilyInPolyTime.map raise_polytime.tidy))).comp (queries_time.comp (adjusted_time c))

attribute [local irreducible] PrescribedOracleGrid.params PrescribedOracleGrid.reconstruct
  PrescribedOracleGrid.queries FixedCouplingPolynomial.multiply adjusted
@[fun_prop] theorem multiplier_time (s : ℕ×ℕ → Fraction)
    (hs : ComputableInPolyTime s (encPair encUnary encUnary) fractionEncoding) (c : ℕ) :
    ComputableInPolyTime (multiplier s c) inputEnc fractionEncoding := by unfold multiplier; fun_prop

@[fun_prop] theorem normalized_time : ComputableInPolyTime
    (fun z : Fraction × Responses => normalizeRows z.1 z.2) (encPair fractionEncoding respEnc) respEnc := by
  unfold normalizeRows
  apply ComputableInPolyTime.mapWithInput (encA:=encList fractionEncoding)
  · exact .snd _ _
  · apply ComputableInPolyTime.mapWithInput (encA:=fractionEncoding)
    · exact .snd _ _
    · exact FixedCouplingPolynomial.multiply_polytime.comp (show ComputableInPolyTime
        (fun z : ((Fraction×Responses)×List Fraction)×Fraction => (z.1.1.1,z.2)) _ _ by fun_prop)

attribute [local irreducible] normalizeRows multiplier PrescribedCouplingPrecision.post

theorem finish_time (s t : ℕ×ℕ → Fraction)
    (hs : ComputableInPolyTime s (encPair encUnary encUnary) fractionEncoding)
    (ht : ComputableInPolyTime t (encPair encUnary encUnary) fractionEncoding) (c : ℕ) :
    ComputableInPolyTime (fun z : Input×Responses => finish s t c z.1 z.2)
      (encPair inputEnc respEnc) gaussianEncoding := by
  have hscale := multiplier_time s hs c
  have hy : ComputableInPolyTime (fun z : Input×Responses => reconstruct (adjusted c z.1)
      (normalizeRows (multiplier s c z.1) z.2)) (encPair inputEnc respEnc) gaussianEncoding := by
    have hx := ComputableInPolyTime.fst inputEnc respEnc
    have hr := ComputableInPolyTime.snd inputEnc respEnc
    apply (reconstruct_time.comp (((adjusted_time c).comp hx).prod
      (normalized_time.comp ((hscale.comp hx).prod hr)))).of_enc_eq
    intro z; rfl
  apply ((post_time t ht c).comp ((show ComputableInPolyTime
    (fun z : Input×Responses => (z.1.1.1.length,z.1.2)) (encPair inputEnc respEnc) (encPair encUnary encUnary) by fun_prop).prod hy)).of_enc_eq
  intro z; rfl

theorem query_data (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n L : ℕ) (q)
    (hq : q∈(queries (input pz pw n L)).flatten) :
    q.1.2.length=4+n ∧ q.2=(params (input pz pw n L)).2.2 ∧ 0<q.1.1 ∧
    ∃ E,RealSliceFiniteQuery.Admissible (EncodedPhysicalQuerySemantics.decodedMomenta q n) E := by
  have hlen : (parentList pz n).length=n := List.length_ofFn
  unfold queries params input at hq; rw [hlen,EncodedQueryFamilySemantics.grid_eq] at hq
  obtain ⟨row,hr,ha⟩ := List.mem_flatten.mp hq
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp ha
  have ht := EncodedQueryRecovery.query_correct pz pw n L (L+EncodedPrimalQueries.softGuard n) (L+EncodedPrimalQueries.oracleGuard n)
    (by rw [EncodedPrimalQueriesSemantics.softGuard_eq]) i a
  refine ⟨EncodedPhysicalQuery.compile_length _,?_,ht.1,_,ht.2.2.1⟩
  simpa only [params,input,hlen] using ht.2.2.2

end SourceCountingReduction.PrescribedBatch
