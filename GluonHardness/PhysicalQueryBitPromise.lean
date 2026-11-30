import GluonHardness.PrimalQueryRuntime
import GluonHardness.PrimalQuerySemantics
import Cslib.Foundations.Data.Polynomial.Monotone

/-! Bounds on the actual serialized queries in terms of physical particle count.
The bound includes every momentum integer and the unary precision request. -/
namespace SourceCountingReduction.PhysicalQueryBitPromise
open Turing.MultiTapeTM Color.MedialNetwork Color.EncodedMedialTableSemantics
open Color.EncodedPrimalQueriesSemantics
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
attribute [local irreducible] EncodedQueryFamily.compile EncodedPrimalQueries.word
  EncodedPrimalQueries.mix EncodedPrimalQueries.emissions

/-- A uniform unary-computable envelope for a query-family parameter encoding. -/
def parameterBound (n : Nat) : Nat :=
  100*(n+1)^2+2*EncodedPrimalQueries.softGuard n+EncodedPrimalQueries.oracleGuard n+100

theorem parameterBound_polytime : ComputableInPolyTime parameterBound encUnary encUnary := by
  have hs := PrimalQueryRuntime.softGuard_polytime
  have ho := PrimalQueryRuntime.oracleGuard_polytime
  unfold parameterBound
  simp only [pow_succ,pow_zero]
  fun_prop

theorem encoded_member_le {α : Type} (enc : α ↪ List Bool) (a : α) (l : List α) (ha : a∈l) :
    (enc a).length≤(encList enc l).length := by
  rw [length_encList]
  have hh := List.le_sum_of_mem (List.mem_map.mpr ⟨a,ha,rfl⟩ :
    2*(enc a).length+1∈l.map (fun b=>2*(enc b).length+1))
  omega

theorem word_encoding_le (w : List (Nat×Nat)) (n : Nat)
    (hlen : w.length≤n) (hword : ∀a∈w,a.1≤n+4 ∧ a.2≤n+4) :
    (encList SeedScheduleRuntime.pairEncoding w).length≤n*(6*n+27) := by
  rw [length_encList]
  have hh : (w.map (fun a=>2*(SeedScheduleRuntime.pairEncoding a).length+1)).sum≤
      (w.map (fun _=>6*n+27)).sum := by
    apply List.sum_le_sum
    intro a ha
    have h := hword a ha
    simp only [SeedScheduleRuntime.pairEncoding,length_encPair,encUnary_apply,List.length_replicate]
    omega
  simp only [List.map_const',List.sum_replicate] at hh
  exact hh.trans (Nat.mul_le_mul_right _ hlen)

theorem parameter_encoding_le (x : EncodedQueryFamily.Input) (n : Nat)
    (hg : x.1.1.1≤n) (hm : x.1.1.2≤n) (hw : x.1.2.length≤n)
    (hv : ∀a∈x.1.2,a.1≤n+4 ∧ a.2≤n+4)
    (he : x.2.1≤n+EncodedPrimalQueries.softGuard n)
    (hp : x.2.2≤n+EncodedPrimalQueries.oracleGuard n) :
    (QueryFamilyRuntime.inputEncoding x).length≤parameterBound n := by
  have hh := word_encoding_le x.1.2 n hw hv
  simp only [QueryFamilyRuntime.inputEncoding,SeedScheduleRuntime.inputEncoding,
    SeedScheduleRuntime.pairEncoding,length_encPair,encUnary_apply,List.length_replicate] at ⊢ hh
  unfold parameterBound
  nlinarith

theorem query_legs (x : EncodedQueryFamily.Input) (row : List SharedPhysicalQuery.Query)
    (hr : row∈EncodedQueryFamily.compile x) (q : SharedPhysicalQuery.Query) (hq : q∈row) :
    q.1.2.length=4+(x.1.1.1+(4+x.1.1.1)*x.1.1.2+x.1.2.length) := by
  unfold EncodedQueryFamily.compile EncodedQueryFamily.grid at hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
  unfold EncodedQueryFamily.row at hq
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hq
  simpa only [EncodedQueryFamily.prepare] using EncodedPhysicalQuery.compile_length
    (((EncodedQueryFamily.prepare x).1.1,((EncodedQueryFamily.prepare x).1.2,((j : Int),(s : Int)))),
      (EncodedQueryFamily.prepare x).2)

theorem actual_parameter_bounds {m : Nat} (hm : 0<m) (σ : Equiv.Perm (Dart m)) (i : Nat) :
    let x := EncodedPrimalQueries.parameters (m,rotationTable σ) i
    let n := EncodedPrimalQueries.emissions (m,rotationTable σ) i
    x.1.1.1≤n ∧ x.1.1.2≤n ∧ x.1.2.length≤n ∧
      (∀a∈x.1.2,a.1≤n+4 ∧ a.2≤n+4) ∧
      x.2.1≤n+EncodedPrimalQueries.softGuard n ∧
      x.2.2≤n+EncodedPrimalQueries.oracleGuard n := by
  dsimp only
  let s := EncodedPrimalQueries.sites m i
  let w := EncodedPrimalQueries.word (m,rotationTable σ) i
  let k := EncodedPrimalQueries.mix (m,rotationTable σ) i
  let n := EncodedPrimalQueries.emissions (m,rotationTable σ) i
  have hs : 4≤s := sites_ge_four hm i
  have hn : n=s-4+s*k+w.length := by unfold n EncodedPrimalQueries.emissions; rfl
  have hk : EncodedPrimalQueries.wordPrecision m≤k := by
    unfold k EncodedPrimalQueries.mix
    exact Nat.le_add_right _ _
  have hkn : k≤n := by nlinarith
  have hprec : EncodedPrimalQueries.wordPrecision m≤n := hk.trans hkn
  have hword : ∀a∈w,a.1≤n+4 ∧ a.2≤n+4 := by
    intro a ha
    dsimp only [w] at ha
    rw [word_eq] at ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    have h1 := b.1.isLt
    have h2 := b.2.isLt
    dsimp only
    change _≤n+4 ∧ _≤n+4
    change _<s at h1 h2
    omega
  change s-4≤n ∧ k≤n ∧ w.length≤n ∧ _ ∧
    EncodedPrimalQueries.wordPrecision m+EncodedPrimalQueries.softGuard n≤_ ∧
    EncodedPrimalQueries.wordPrecision m+EncodedPrimalQueries.oracleGuard n≤_
  exact ⟨by omega,hkn,by omega,hword,Nat.add_le_add_right hprec _,Nat.add_le_add_right hprec _⟩

theorem actual_query_legs {m : Nat} (hm : 0<m) (σ : Equiv.Perm (Dart m)) (i : Nat)
    (row : List SharedPhysicalQuery.Query) (hr : row∈EncodedPrimalQueries.family (m,rotationTable σ) i)
    (q : SharedPhysicalQuery.Query) (hq : q∈row) :
    q.1.2.length=4+EncodedPrimalQueries.emissions (m,rotationTable σ) i := by
  have hh := query_legs (EncodedPrimalQueries.parameters (m,rotationTable σ) i) row hr q hq
  have hs := sites_ge_four hm i
  have he : 4+(EncodedPrimalQueries.sites m i-4)=EncodedPrimalQueries.sites m i := by omega
  simpa only [EncodedPrimalQueries.parameters,he,EncodedPrimalQueries.emissions] using hh

/-- One uniform polynomial bounds the complete serialized physical query by its
own particle count, for every positive-size genuine primal rotation family. -/
theorem family_polynomial_bound : ∃P : Polynomial Nat,∀(m : Nat) (hm : 0<m)
    (σ : Equiv.Perm (Dart m)) (i : Nat) (row : List SharedPhysicalQuery.Query),
    row∈EncodedPrimalQueries.family (m,rotationTable σ) i → ∀q∈row,
      (SharedPhysicalQueryRuntime.queryEncoding q).length≤P.eval q.1.2.length := by
  obtain ⟨P,hP⟩ := QueryFamilyRuntime.compile_polytime.polyBounded_length.exists_polynomial
  obtain ⟨Q,hQ⟩ := parameterBound_polytime.polyBounded.exists_polynomial
  refine ⟨P.comp Q,?_⟩
  intro m hm σ i row hr q hq
  let x := EncodedPrimalQueries.parameters (m,rotationTable σ) i
  let n := EncodedPrimalQueries.emissions (m,rotationTable σ) i
  obtain ⟨hg,hk,hw,hv,he,hp⟩ := actual_parameter_bounds hm σ i
  have hx : (QueryFamilyRuntime.inputEncoding x).length≤parameterBound n :=
    parameter_encoding_le x n hg hk hw hv he hp
  have hn : parameterBound n≤Q.eval n := by simpa only [encUnary_apply,List.length_replicate] using hQ n
  have hl : n≤q.1.2.length := by rw [actual_query_legs hm σ i row hr q hq]; omega
  have h1 := encoded_member_le SharedPhysicalQueryRuntime.queryEncoding q row hq
  have h2 := encoded_member_le (encList SharedPhysicalQueryRuntime.queryEncoding) row
    (EncodedQueryFamily.compile x) hr
  have h3 := hP x
  rw [Polynomial.eval_comp]
  exact (h1.trans h2).trans (h3.trans (P.eval_mono (hx.trans (hn.trans (Q.eval_mono hl)))))

/-- The same polynomial bounds every query in the complete primal query array. -/
theorem primal_polynomial_bound : ∃P : Polynomial Nat,∀(m : Nat) (hm : 0<m)
    (σ : Equiv.Perm (Dart m)) (q : SharedPhysicalQuery.Query),
    q∈(EncodedPrimalQueries.compile (m,rotationTable σ)).flatten.flatten →
      (SharedPhysicalQueryRuntime.queryEncoding q).length≤P.eval q.1.2.length := by
  obtain ⟨P,hP⟩ := family_polynomial_bound
  refine ⟨P,?_⟩
  intro m hm σ q hq
  obtain ⟨row,hr,hq⟩ := List.mem_flatten.mp hq
  obtain ⟨family,hf,hr⟩ := List.mem_flatten.mp hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
  exact hP m hm σ i row hr q hq

#print axioms family_polynomial_bound
#print axioms primal_polynomial_bound
end SourceCountingReduction.PhysicalQueryBitPromise
