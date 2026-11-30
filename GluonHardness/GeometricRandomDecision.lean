import GluonHardness.GeometricRandomRuntime

noncomputable section
namespace GeometricHamiltonian.BinaryReduction
open Finset Labels GeometricHamiltonian SourceCountingReduction RationalInterpolationRuntime LogarithmicPhysicalMedian
open Cslib
attribute [local instance] Classical.propDecidable

variable {m : ℕ} (G : Labels m)
def correctAt (G : Labels m) (i : ℕ) (v : Fraction) := v.2≠0 ∧ G.relative (value v) i

private theorem clean_good (F : Seeded) (p : Polynomial ℕ) (i : Nodes m)
    (h : let q := query (encode G) i
      2*2^(needed p q)≤3*(univ.filter (fun s : Fin (needed p q) → Bool =>
        correctAt G i (F (q,List.ofFn s)))).card) :
    let q := query (encode G) i
    let B := blockSize p (encode G)
    2*2^B≤3*(univ.filter (fun s : Fin B → Bool =>
      G.relative (value (clean F p q (List.ofFn s))) i)).card := by
  let q := query (encode G) i
  have hq : q∈queries (encode G) := List.mem_map.mpr ⟨i,by simp [i.isLt],rfl⟩
  have hh := SeededMedianTapeSemantics.padded_good (sufficient p _ hq)
    (fun s => correctAt G i (F (q,s))) h
  refine hh.trans (Nat.mul_le_mul_left 3 (card_le_card ?_))
  intro s hs
  simp only [mem_filter,mem_univ,true_and] at hs ⊢
  change G.relative (value (clean F p q (List.ofFn s))) i
  rw [clean,ActualFractionSanitize.unchanged _ hs.1]; exact hs.2

private theorem reconstruct_congr {f g : ℕ → ℚ} (h : ∀ i<m.choose 2+1,f i=g i) :
    G.reconstruct f=G.reconstruct g := by
  unfold reconstruct
  congr 2
  apply sum_congr rfl
  intro i hi; rw [h i (mem_range.mp hi)]

set_option maxHeartbeats 1500000 in
theorem random_count (F : Seeded) (p : Polynomial ℕ) (hm : 3≤m)
    (hg : ∀ i : Nodes m,let q := query (encode G) i
      2*2^(needed p q)≤3*(univ.filter (fun s : Fin (needed p q) → Bool =>
        correctAt G i (F (q,List.ofFn s)))).card) :
    2*2^(coins p (encode G))≤3*(univ.filter (fun tape : Fin (coins p (encode G)) → Bool =>
      randomRun F p (encode G,List.ofFn tape)=decide G.hamiltonian)).card := by
  classical
  let B := blockSize p (encode G)
  let r := halfRepeats (m.choose 2+1)
  let q := fun i => query (encode G) i
  let g := fun (i : Nodes m) (s : Fin B → Bool) => clean F p (q i) (List.ofFn s)
  have hh := G.median_decision hm g (fun i s => ActualFractionSanitize.valid _) (fun i => by
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    exact clean_good G F p i (hg i))
  have hr : repeats (encode G)=r := by simp [repeats,r]
  let bad := fun tape : Fin (2*r*B) → Bool =>
    randomRun F p (encode G,List.ofFn tape)≠decide G.hamiltonian
  have eq : (univ.filter bad).card =
      (univ.filter (fun ω : Fin (2*r) → Fin B → Bool =>
        ¬(G.hamiltonian ↔ Labels.eta m/2<G.reconstruct (medianAnswer g ω)))).card := by
    apply Finset.card_equiv BitString.blocksEquiv
    intro tape
    simp only [mem_filter,mem_univ,true_and,bad,BitString.blocksEquiv_apply]
    let a := (List.range (m.choose 2+1)).map (fun i => median F p ((r,B,List.ofFn tape),q i))
    have ha (i) (hi : i<m.choose 2+1) : a.getD i (0,1) =
        ActualFractionMedian.median (List.ofFn (fun k : Fin (2*r) => g ⟨i,hi⟩ (BitString.block tape k))) := by
      simpa [a,g,List.getD_eq_getElem?_getD,hi] using median_ofFn F p r B tape (q i)
    have hv (i) (hi : i<m.choose 2+1) : (a.getD i (0,1)).2≠0 := by
      rw [ha i hi]
      apply ActualFractionMedianSemantics.median_valid
      intro v hv; obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hv
      exact ActualFractionSanitize.valid _
    have val := reconstruct_congr G (f:=reply a) (g:=medianAnswer g (fun k => BitString.block tape k))
      (fun i hi => by simp only [reply,medianAnswer,dif_pos hi,ha i hi])
    have decideEq : randomRun F p (encode G,List.ofFn tape)=verdict (encode G) a := by
      simp [randomRun,queries,hr,B,q,a,List.map_map,Function.comp_def]
    rw [decideEq]
    have hc := verdict_compare G hm a hv
    rw [val] at hc
    apply not_congr
    constructor
    · intro h; rw [h,decide_eq_true_eq] at hc; exact hc
    · intro h; apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]; exact hc.trans h.symm
  have herr : 3*(univ.filter bad).card≤2^(2*r*B) := by
    rw [eq]
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,←pow_mul,Nat.mul_comm B] using hh
  have hsum := card_filter_add_card_filter_not (s:=(univ : Finset (Fin (2*r*B) → Bool)))
    (fun tape => randomRun F p (encode G,List.ofFn tape)=decide G.hamiltonian)
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hsum
  unfold coins; rw [hr]
  let good := fun tape : Fin (2*r*B) → Bool => randomRun F p (encode G,List.ofFn tape)=decide G.hamiltonian
  have hsum' : (univ.filter good).card+(univ.filter bad).card=2^(2*r*B) := by
    convert hsum using 2 <;> apply congrArg Finset.card <;> ext tape <;> simp [bad,good]
  have result : 2*2^(2*r*B)≤3*(univ.filter good).card := by omega
  convert result using 2

end GeometricHamiltonian.BinaryReduction
