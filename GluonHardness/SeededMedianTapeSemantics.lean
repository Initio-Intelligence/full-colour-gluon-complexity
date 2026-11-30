import GluonHardness.SeededPhysicalMedian
import GluonHardness.ActualFractionMedianBatch
import Complexity.Foundations.Data.BitString.WordCount

/-! Distributional correctness of the literal tape slicing used by the physical
median. Uniform flat tapes are equivalent to tuples of uniform fixed-size blocks;
query-specific shorter tapes are obtained by exact prefix counting. -/
noncomputable section
namespace SourceCountingReduction.SeededMedianTapeSemantics
open RationalInterpolationRuntime Finset Cslib
attribute [local instance] Classical.propDecidable

theorem evaluate_ofFn (F : SharedPhysicalQuery.Query × List Bool → Fraction)
    (r B : Nat) (tape : Fin (2*r*B) → Bool) (q : SharedPhysicalQuery.Query) :
    SeededPhysicalMedian.evaluate F ((r,B,List.ofFn tape),q)=
      ActualFractionMedian.median (List.ofFn (fun i : Fin (2*r)=>
        ActualFractionSanitize.sanitize (F (q,List.ofFn (BitString.block tape i))))) := by
  unfold SeededPhysicalMedian.evaluate
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hib : i<2*r := by simpa using hj
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact congrArg (fun bits=>ActualFractionSanitize.sanitize (F (q,bits)))
      (BitString.listBlock_ofFn tape ⟨i,hib⟩)

theorem padded_good {k B : Nat} (hkb : k≤B) (good : List Bool → Prop)
    (hg : 2*2^k≤3*(univ.filter (fun s : Fin k → Bool=>good (List.ofFn s))).card) :
    2*2^B≤3*(univ.filter (fun s : Fin B → Bool=>good ((List.ofFn s).take k))).card := by
  classical
  rw [BitString.card_filter_take hkb good]
  have hp : 2^B=2^(B-k)*2^k := by rw [←pow_add,Nat.sub_add_cancel hkb]
  rw [hp]
  have hh := Nat.mul_le_mul_left (2^(B-k)) hg
  nlinarith

theorem batch_one_third {Q : Type} [Fintype Q]
    (F : SharedPhysicalQuery.Query × List Bool → Fraction) (query : Q → SharedPhysicalQuery.Query)
    (B : Nat) (μ t : Q → Real)
    (hgood : ∀q,2*2^B≤3*(univ.filter (fun s : Fin B → Bool=>
      |(value (ActualFractionSanitize.sanitize (F (query q,List.ofFn s))) : Real)-μ q|≤t q)).card) :
    let r := 24*(Fintype.card Q+1)
    3*(univ.filter (fun tape : Fin (2*r*B) → Bool=>∃q,
      t q < |(value (SeededPhysicalMedian.evaluate F ((r,B,List.ofFn tape),query q)) : Real)-μ q|)).card≤
        2^(2*r*B) := by
  classical
  dsimp only
  let r := 24*(Fintype.card Q+1)
  let g (q : Q) (s : Fin B → Bool) := ActualFractionSanitize.sanitize (F (query q,List.ofFn s))
  have hh := ActualFractionMedianBatch.batch_one_third g
    (fun q s=>ActualFractionSanitize.valid _) μ t (by
      intro q
      simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using hgood q)
  have hc : (univ.filter (fun tape : Fin (2*r*B) → Bool=>∃q,
      t q < |(value (SeededPhysicalMedian.evaluate F ((r,B,List.ofFn tape),query q)) : Real)-μ q|)).card=
    (univ.filter (fun blocks : Fin (2*r) → (Fin B → Bool)=>∃q,
      t q < |(value (ActualFractionMedian.median (List.ofFn (fun i=>g q (blocks i)))) : Real)-μ q|)).card := by
    apply Finset.card_equiv BitString.blocksEquiv
    intro tape
    simp only [mem_filter,mem_univ,true_and,evaluate_ofFn,BitString.blocksEquiv_apply,g]
  change 3*(univ.filter (fun tape : Fin (2*r*B) → Bool=>∃q,
    t q < |(value (SeededPhysicalMedian.evaluate F ((r,B,List.ofFn tape),query q)) : Real)-μ q|)).card≤_
  rw [hc]
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,←pow_mul,Nat.mul_comm B] using hh

#print axioms evaluate_ofFn
#print axioms padded_good
#print axioms batch_one_third
end SourceCountingReduction.SeededMedianTapeSemantics
