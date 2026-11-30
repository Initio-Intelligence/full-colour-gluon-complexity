import GluonHardness.PrescribedBatch

namespace SourceCountingReduction.PrescribedPhysicalAccess
open Turing.MultiTapeTM PrescribedOracleGrid PrescribedCouplingPrecision PrescribedBatch
open RationalInterpolationRuntime GaussianInterpolationRuntime GaussianRecoveryRuntime
open EncodedParentHierarchy Color CoupledPrescribedMaps SharedPhysicalQueryRuntime
open FixedCouplingPhysicalEvaluator FixedAlgebraicCouplingNormalization FixedCouplingBisection
set_option maxHeartbeats 1200000

private theorem map_rows {α β : Type} (fs : List (List α)) (f h : α → β)
    (eq : ∀ x∈fs.flatten,f x=h x) : fs.map (List.map f)=fs.map (List.map h) := by
  apply List.map_congr_left
  intro row hr; apply List.map_congr_left
  intro x hx; exact eq x (List.mem_flatten.mpr ⟨row,hr,hx⟩)

theorem accuracy (g : ℝ) (hg : g≠0) (s t : ℕ×ℕ → Fraction)
    (hsd : ∀ n k,0<(s (n,k)).2) (htd : ∀ n k,0<(t (n,k)).2)
    (hs : ∀ n k,|lower (s (n,k))-(g^(2*n))⁻¹|≤(1/2:ℝ)^k*(g^(2*n))⁻¹)
    (ht : ∀ n k,|lower (t (n,k))-(g^2/2)^n|≤(1/2:ℝ)^k*(g^2/2)^n)
    (c : ℕ) (hc : g^2/2≤(2:ℝ)^c) (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n L : ℕ)
    (f : SharedPhysicalQuery.Query → Fraction)
    (hf : ∀ q∈(batch c (input pz pw n L)).flatten,FixedCouplingPhysicalEvaluator.Accurate g q (f q)) :
    let x := input pz pw n L
    let answer := finish s t c x ((batch c x).map (List.map f))
    Valid answer ∧ ‖complexValue answer-Matrix.trace (sequence g pz pw FourGluonSeed.seed n)‖≤(1/2:ℝ)^L := by
  let x := input pz pw n L
  let u := PrescribedCouplingPrecision.guard c n L
  let x' := input pz pw n u
  have hlen : x.1.1.length=n := List.length_ofFn
  have hx : adjusted c x=x' := by change (x.1,PrescribedCouplingPrecision.guard c x.1.1.length L)=_; rw [hlen]; rfl
  let qs := queries x'
  let F := FixedCouplingPhysicalEvaluator.normalize s f
  have hf' (q) (hq : q∈qs.flatten) : PhysicalAccuracyExtension.Accurate q (F q) := by
    apply normalizeReply_accurate g hg s hsd hs
    apply hf
    obtain ⟨row,hr,hq'⟩ := List.mem_flatten.mp hq
    change raise q∈((queries (adjusted c x)).map (List.map raise)).flatten
    rw [hx]
    exact List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨row,hr,rfl⟩,List.mem_map.mpr ⟨q,hq',rfl⟩⟩
  obtain ⟨H,hH,hEq⟩ := PhysicalAccuracyExtension.extend qs.flatten F hf'
  have heq (q) (hq : q∈qs.flatten) :
      FixedCouplingPolynomial.multiply (multiplier s c x) (f (raise q))=H q := by
    rw [hEq q hq]
    have hd := query_data pz pw n u q hq
    unfold F FixedCouplingPhysicalEvaluator.normalize normalizeReply multiplier
    rw [hx,hlen,hd.1,hd.2.1]; congr 3 <;> omega
  have rows : normalizeRows (multiplier s c x) ((batch c x).map (List.map f))=qs.map (List.map H) := by
    simp only [normalizeRows,batch,hx,List.map_map,Function.comp_def,qs]
    exact map_rows qs _ H heq
  let y := run H x'
  have hy := run_spec H hH pz pw n u
  change Valid y ∧ _ at hy
  have hy' : finish s t c x ((batch c x).map (List.map f))=post t c n L y := by
    unfold finish; rw [rows,hx,hlen]; rfl
  change Valid (finish s t c x _) ∧ _
  rw [hy']
  refine ⟨post_valid t htd c n L y hy.1,?_⟩
  have h := post_error (g^2/2) (by positivity) c hc t ht n L _ y hy.1 hy.2
  rw [normalization,Matrix.trace_smul]
  simpa only [factor,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat,smul_eq_mul] using h

/-- Two native polynomial-time machines generate the entire query batch and decode
its replies. Accuracy is needed only at the finitely many generated physical queries. -/
theorem exists_scheme (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g) :
    ∃ (ask : Input → List (List SharedPhysicalQuery.Query)) (decode : Input×Responses → GaussianFraction),
      ComputableInPolyTime ask inputEnc (encList (encList queryEncoding)) ∧
      ComputableInPolyTime decode (encPair inputEnc respEnc) gaussianEncoding ∧
      ∀ (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n L : ℕ),let x := input pz pw n L
        (∀ q∈(ask x).flatten,q.1.2.length=4+n ∧ 0<q.1.1 ∧
          ∃ E,RealSliceFiniteQuery.Admissible (EncodedPhysicalQuerySemantics.decodedMomenta q n) E) ∧
        ∀ f : SharedPhysicalQuery.Query → Fraction,
          (∀ q∈(ask x).flatten,FixedCouplingPhysicalEvaluator.Accurate g q (f q)) →
          let y := decode (x,(ask x).map (List.map f))
          Valid y ∧ ‖complexValue y-Matrix.trace (sequence g pz pw FourGluonSeed.seed n)‖≤(1/2:ℝ)^L := by
  obtain ⟨s,hs,hsd,hse⟩ := exists_inverse_coupling_powers g hg ha
  have hal : IsAlgebraic ℚ (g^2/2) := by
    rw [div_eq_mul_inv,isAlgebraic_iff_isIntegral]
    have h₂ : IsIntegral ℚ (algebraMap ℚ ℝ ((2:ℚ)⁻¹)) := isIntegral_algebraMap
    exact (ha.pow 2).isIntegral.mul (by simpa using h₂)
  obtain ⟨t,ht,htd,hte⟩ := exists_relative_powers (g^2/2) (by positivity) hal
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt (g^2/2) (by norm_num : (1:ℝ)<2)
  refine ⟨batch c,fun z => finish s t c z.1 z.2,batch_time c,finish_time s t hs ht c,?_⟩
  intro pz pw n L; dsimp only
  refine ⟨?_,accuracy g hg s t hsd htd hse hte c hc.le pz pw n L⟩
  intro q hq
  obtain ⟨row,hr,hm⟩ := List.mem_flatten.mp hq
  obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hr
  obtain ⟨q,hq',rfl⟩ := List.mem_map.mp hm
  have hlen : (parentList pz n).length=n := List.length_ofFn
  have hx : adjusted c (input pz pw n L)=input pz pw n (PrescribedCouplingPrecision.guard c n L) := by
    simp [adjusted,input,hlen]
  rw [hx] at hr'
  have h := query_data pz pw n _ q (List.mem_flatten.mpr ⟨r,hr',hq'⟩)
  exact ⟨h.1,h.2.2⟩

end SourceCountingReduction.PrescribedPhysicalAccess
