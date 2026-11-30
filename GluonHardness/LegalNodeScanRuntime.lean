import GluonHardness.RationalInterpolationRuntime

/-! Executable bounded scan for exact nonzeros of Gaussian integer polynomials.
Scan bounds are unary; coefficients and evaluated integers are binary. -/
namespace SourceCountingReduction.LegalNodeScanRuntime
open Turing.MultiTapeTM
set_option maxHeartbeats 2000000
abbrev Coefficients := List ℤ
abbrev GaussianPolynomial := Coefficients × Coefficients
abbrev coefficientEncoding := encList encIntBin
abbrev polynomialEncoding := encPair coefficientEncoding coefficientEncoding
abbrev scanEncoding := encPair encUnary polynomialEncoding

def eval (cs : Coefficients) (x : ℤ) : ℤ :=
  (cs.zipIdx.map (fun ci => ci.1 * (List.replicate ci.2 x).prod)).sum

noncomputable def polynomial (cs : Coefficients) : Polynomial ℤ :=
  (cs.zipIdx.map (fun ci => Polynomial.C ci.1 * Polynomial.X^ci.2)).sum

def nonzeroAt (P : GaussianPolynomial) (x : ℕ) : Bool :=
  !(decide (eval P.1 x = 0) && decide (eval P.2 x = 0))

def scan (bound : ℕ) (P : GaussianPolynomial) : List ℕ :=
  (List.range bound).filter (nonzeroAt P)

def select (count bound : ℕ) (P : GaussianPolynomial) : List ℕ :=
  (scan bound P).take count

@[fun_prop] theorem eval_polytime :
    ComputableInPolyTime (fun p : Coefficients × ℤ => eval p.1 p.2)
      (encPair coefficientEncoding encIntBin) encIntBin := by
  unfold eval
  fun_prop

@[fun_prop] theorem nonzeroAt_polytime :
    ComputableInPolyTime (fun p : GaussianPolynomial × ℕ => nonzeroAt p.1 p.2)
      (encPair polynomialEncoding encUnary) encBool := by
  unfold nonzeroAt
  fun_prop

@[fun_prop] theorem scan_polytime : ComputableInPolyTime (fun p : ℕ × GaussianPolynomial => scan p.1 p.2)
    scanEncoding (encList encUnary) := by
  unfold scan
  fun_prop

theorem select_polytime : ComputableInPolyTime
    (fun p : ℕ × (ℕ × GaussianPolynomial) => select p.1 p.2.1 p.2.2)
    (encPair encUnary scanEncoding) (encList encUnary) := by
  unfold select
  fun_prop

theorem eval_correct (cs : Coefficients) (x : ℤ) :
    eval cs x = (polynomial cs).eval x := by
  unfold eval polynomial
  change _ = (Polynomial.evalRingHom x) _
  rw [map_list_sum]
  simp [List.map_map,Function.comp_def]

theorem mem_scan (bound : ℕ) (P : GaussianPolynomial) (x : ℕ) :
    x ∈ scan bound P ↔ x<bound ∧
      ((polynomial P.1).eval (x : ℤ)≠0 ∨ (polynomial P.2).eval (x : ℤ)≠0) := by
  simp [scan,nonzeroAt,eval_correct]

theorem scan_nodup (bound : ℕ) (P : GaussianPolynomial) : (scan bound P).Nodup :=
  (List.nodup_range).filter _

theorem select_nodup (count bound : ℕ) (P : GaussianPolynomial) :
    (select count bound P).Nodup := (scan_nodup bound P).take

theorem mem_select (count bound : ℕ) (P : GaussianPolynomial) (x : ℕ)
    (hx : x∈select count bound P) : x<bound ∧
      ((polynomial P.1).eval (x : ℤ)≠0 ∨ (polynomial P.2).eval (x : ℤ)≠0) :=
  (mem_scan bound P x).mp (List.mem_of_mem_take hx)

theorem select_length (count bound : ℕ) (P : GaussianPolynomial)
    (h : count≤(scan bound P).length) : (select count bound P).length=count := by
  simp [select,Nat.min_eq_left h]

theorem scan_length_lower (bound : ℕ) (P : GaussianPolynomial) (Q : Polynomial ℤ)
    (hQ : Q≠0) (hroot : ∀ x : ℕ, nonzeroAt P x=false → Q.eval (x : ℤ)=0) :
    bound≤(scan bound P).length+Q.natDegree := by
  classical
  let bad := (Finset.range bound).filter (fun x => nonzeroAt P x=false)
  have hb : bad.card≤Q.natDegree := by
    let roots := bad.image (fun x : ℕ => (x : ℤ))
    have hi : Function.Injective (fun x : ℕ => (x : ℤ)) := Int.ofNat_injective
    have hc : roots.card=bad.card := Finset.card_image_of_injective _ hi
    rw [← hc]
    apply Polynomial.card_le_degree_of_subset_roots
    intro z hz
    change z ∈ bad.image (fun x : ℕ => (x : ℤ)) at hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact (Polynomial.mem_roots hQ).mpr (hroot x (Finset.mem_filter.mp hx).2)
  have hscan : (scan bound P).length =
      ((Finset.range bound).filter (fun x => nonzeroAt P x=true)).card := by
    rw [← List.toFinset_card_of_nodup (scan_nodup bound P)]
    have hrange : (List.range bound).toFinset=Finset.range bound := by ext x; simp
    simp [scan,List.toFinset_filter,hrange]
  have hc := Finset.card_filter_add_card_filter_not
    (s := Finset.range bound) (fun x => nonzeroAt P x=true)
  simp only [Finset.card_range, Bool.not_eq_true] at hc
  rw [hscan]
  dsimp [bad] at hb
  omega

 theorem bounded_select_length (P : GaussianPolynomial) (K : ℕ)
    (hP : polynomial P.1≠0 ∨ polynomial P.2≠0)
    (hdeg : (polynomial P.1).natDegree≤K ∧ (polynomial P.2).natDegree≤K) :
    (select (K+1) (2*K+1) P).length=K+1 := by
  apply select_length
  have h (x : ℕ) (hx : nonzeroAt P x=false) :
      (polynomial P.1).eval (x : ℤ)=0 ∧ (polynomial P.2).eval (x : ℤ)=0 := by
    simpa [nonzeroAt,eval_correct] using hx
  rcases hP with hP|hP
  · have hb := scan_length_lower (2*K+1) P (polynomial P.1) hP (fun x hx => (h x hx).1)
    omega
  · have hb := scan_length_lower (2*K+1) P (polynomial P.2) hP (fun x hx => (h x hx).2)
    omega

def boundedSelect (K : ℕ) (P : GaussianPolynomial) : List ℕ := select (K+1) (2*K+1) P

theorem boundedSelect_polytime : ComputableInPolyTime
    (fun p : ℕ × GaussianPolynomial => boundedSelect p.1 p.2)
    scanEncoding (encList encUnary) := by
  unfold boundedSelect
  have hs := select_polytime
  fun_prop

theorem boundedSelect_correct (P : GaussianPolynomial) (K : ℕ)
    (hP : polynomial P.1≠0 ∨ polynomial P.2≠0)
    (hdeg : (polynomial P.1).natDegree≤K ∧ (polynomial P.2).natDegree≤K) :
    (boundedSelect K P).Nodup ∧ (boundedSelect K P).length=K+1 ∧
      ∀ x ∈ boundedSelect K P, x<2*K+1 ∧
        ((polynomial P.1).eval (x : ℤ)≠0 ∨ (polynomial P.2).eval (x : ℤ)≠0) :=
  ⟨select_nodup _ _ _,bounded_select_length P K hP hdeg, fun x hx => mem_select _ _ _ x hx⟩

#print axioms boundedSelect_polytime
#print axioms boundedSelect_correct
#print axioms bounded_select_length
#print axioms eval_polytime
#print axioms nonzeroAt_polytime
#print axioms scan_polytime
#print axioms select_polytime
#print axioms eval_correct
#print axioms mem_scan
end SourceCountingReduction.LegalNodeScanRuntime
