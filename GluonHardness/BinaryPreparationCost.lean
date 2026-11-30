import GluonHardness.BinaryVertexWeights
import GluonHardness.BinarySupportCache

namespace Color.BinaryPreparationCost
open Turing.MultiTapeTM SourceCountingReduction RationalInterpolationRuntime GaussianRecoveryRuntime
open BinaryScatteringPreparation BinaryVertexWeights
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem scalar_size {L : ℕ} (x : ℚ) (hn : |x.num|≤(2:ℤ)^L) (hd : x.den≤2^L) :
    (fractionEncoding (rat x)).length≤3*L+7 := by
  have hn' : x.num.natAbs≤2^L := by exact_mod_cast (show (x.num.natAbs:ℤ)≤2^L by rwa [Int.natCast_natAbs])
  have htwo : 0<2^L := pow_pos (by decide) _
  have a : x.num.natAbs.size≤L+1 := Nat.size_le.mpr (by rw [pow_succ]; omega)
  have b : x.den.size≤L+1 := Nat.size_le.mpr (by rw [pow_succ]; omega)
  simp only [rat,fractionEncoding,length_encPair,length_encIntBin,Int.natAbs_natCast]; omega

theorem momenta_size {n L} (p : Fin n → RationalMomentumHeight.Q4) (hp : ∀ i,RationalMomentumHeight.Height L (p i)) :
    (momsEnc (encoded p)).length≤n*(54*L+135) := by
  have h := length_encList_le fourEnc (encoded p) (b:=27*L+67) (by
    intro v hv; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    have h (j : Fin 4) := scalar_size (p i j) (hp i j).1 (hp i j).2
    simp only [fractionEncoding,length_encPair] at h
    simp only [fourEnc,length_encPair]; linarith [h 0,h 1,h 2,h 3])
  simpa only [encoded,momsEnc,List.length_ofFn,show 2*(27*L+67)+1=54*L+135 by omega] using h

theorem mask_size (s : Mask) : (maskEnc s).length≤3*s.length := by
  have h := length_encList_le encBool s (b:=1) (by intro b _; simp)
  simpa [Nat.mul_comm] using h

abbrev Args := (Momenta×Mask)×(ℕ×Triple)
noncomputable abbrev argsEnc := encPair inputEnc (encPair encUnary triEnc)

/-- The two mask-dependent rounded entries needed at a given component address. -/
def entries (t : Args) : ℤ×ℤ :=
  (BinaryQuadraticRounding.approximate t.2.1 (cubic t.1.1 t.1.2 t.2.2.1.1 t.2.2.1.2 t.2.2.2),
   BinaryQuadraticRounding.nearest t.2.1 (reciprocal t.1.1 t.1.2))

theorem entries_time : ComputableInPolyTime entries argsEnc (encPair encIntBin encIntBin) := by
  have a : ComputableInPolyTime (fun t : Args => t.1) argsEnc inputEnc := by fun_prop
  have b : ComputableInPolyTime (fun t : Args => t.2.1) argsEnc encUnary := by fun_prop
  have j : ComputableInPolyTime (fun t : Args => t.2.2) argsEnc triEnc := by fun_prop
  have hc := cubic_polytime.comp (a.prod j)
  have hr := reciprocal_polytime.comp a
  have h := (BinaryQuadraticRounding.approximate_polytime.comp (b.prod hc)).prod
    (BinaryQuadraticRounding.nearest_polytime.comp (b.prod hr))
  exact h

noncomputable def addressBound := Finset.univ.sup (fun j : Triple => (triEnc j).length)
def sizeBound (A n L b : ℕ) := 4*(n*(54*L+135))+6*n+2*b+A+4

theorem args_size {n L} (p : Fin n → RationalMomentumHeight.Q4) (hp : ∀ i,RationalMomentumHeight.Height L (p i))
    (s : Mask) (hs : s.length=n) (b : ℕ) (j : Triple) :
    (argsEnc ((encoded p,s),(b,j))).length≤sizeBound addressBound n L b := by
  have ha : (triEnc j).length≤addressBound := by unfold addressBound; apply Finset.le_sup (f:=fun j : Triple => (triEnc j).length) (Finset.mem_univ j)
  have hm := momenta_size p hp
  have h := mask_size s
  simp only [argsEnc,inputEnc,length_encPair,encUnary_apply,List.length_replicate,sizeBound]
  omega

/-- Evaluate one bounded-cost subroutine at every leaf of the support tree.
Internal nodes extend the reversed mask, and leaves copy it in forward order. -/
def scan (f : Mask → ℕ) : ℕ → List Bool → ℕ
  | 0, acc => acc.length+1+f acc.reverse
  | k+1, acc => 2+scan f k (false::acc)+scan f k (true::acc)

theorem scan_bound {f : Mask → ℕ} {B n : ℕ} (hf : ∀ s,s.length=n → f s≤B)
    (k : ℕ) (acc : List Bool) (ha : acc.length+k=n) :
    scan f k acc+2≤2^k*(n+B+3) := by
  induction k generalizing acc with
  | zero =>
    have h := hf acc.reverse (by simpa only [List.length_reverse,Nat.add_zero] using ha)
    simp only [scan,pow_zero,one_mul,Nat.add_zero] at *; omega
  | succ k ih =>
    have h₁ := ih (false::acc) (by simp only [List.length_cons]; omega)
    have h₂ := ih (true::acc) (by simp only [List.length_cons]; omega)
    simp only [scan,pow_succ]; nlinarith

theorem all_masks_time :
    ∃ (t s : ℕ → ℕ) (C d : ℕ), Cslib.PolynomiallyBounded s ∧
      ComputableInTimeAndSpaceOfLength entries argsEnc (encPair encIntBin encIntBin) t s ∧
      ∀ {n L} (p : Fin n → RationalMomentumHeight.Q4) (_ : ∀ i,RationalMomentumHeight.Height L (p i)) (b : ℕ) (j : Triple),
      scan (fun w => t (argsEnc ((encoded p,w),(b,j))).length) n [] ≤
        2^n*(n+C*(sizeBound addressBound n L b+1)^d+3) := by
  obtain ⟨t,s,ht,hs,hm⟩ := entries_time
  obtain ⟨C,d,h⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  refine ⟨t,s,C,d,hs,hm,?_⟩
  intro n L p hp b j
  apply (Nat.le_add_right _ 2).trans
  apply scan_bound (ha:=by simp)
  intro w hw
  exact (h _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := args_size p hp w hw b j; omega) _))

end Color.BinaryPreparationCost
