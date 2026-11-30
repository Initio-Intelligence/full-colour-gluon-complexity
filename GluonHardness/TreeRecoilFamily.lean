import GluonHardness.TreeSoftRecoil
import GluonHardness.TreeCurrentContinuity

/-! A finite external on-shell family from the explicit two-leg recoil. -/
noncomputable section
namespace Color.TreeRecoilFamily
open FourGluonSeed TreeAmplitudeModel TreeSoftRecoil
open scoped Topology

/-- Only the two selected hard momenta change. -/
def hardMomenta {n : ℕ} (p : Fin n → R4) (i j : Fin n) (q : R4) (t : ℝ) : Fin n → R4 :=
  Function.update (Function.update p i (first (p i) (p j) q t)) j (second (p i) (p j) q t)

/-- Only the first recoil leg's polarization changes. -/
def hardPolarizations {n : ℕ} (p ε : Fin n → R4) (i j : Fin n) (q : R4) (t : ℝ) : Fin n → R4 :=
  Function.update ε i (polarization (p i) (p j) q (ε i) t)

theorem sum_update {n : ℕ} (p : Fin n → R4) (i : Fin n) (x : R4) :
    (∑ k, Function.update p i x k) = (∑ k, p k) + x - p i := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) p]
  abel

theorem hard_conservation {n : ℕ} (p : Fin n → R4) (i j : Fin n) (hij : i ≠ j)
    (q : R4) (t : ℝ) (hcons : (∑ k, p k) = 0) :
    (∑ k, hardMomenta p i j q t k) = -(t • q) := by
  simp only [hardMomenta, sum_update, Function.update_of_ne (Ne.symm hij), hcons, zero_add]
  have h := conservation (p i) (p j) q t
  linear_combination h

theorem hard_null {n : ℕ} (p : Fin n → R4) (i j : Fin n) (hij : i ≠ j)
    (q : R4) (t : ℝ) (hp : ∀ k, dot (p k) (p k) = 0) (hq : dot q q = 0)
    (hd : recoilDenom (p i) (p j) q t ≠ 0) :
    ∀ k, dot (hardMomenta p i j q t k) (hardMomenta p i j q t k) = 0 := by
  intro k
  by_cases hki : k = i
  · subst k
    simpa [hardMomenta,hij] using first_null (p i) (p j) q t (hp i) (hp j) hq hd
  · by_cases hkj : k = j
    · subst k
      simpa [hardMomenta] using second_null (p i) (p j) q t (hp j)
    · simpa [hardMomenta,hki,hkj] using hp k

theorem hard_transverse {n : ℕ} (p ε : Fin n → R4) (i j : Fin n) (hij : i ≠ j)
    (q : R4) (t : ℝ) (hε : ∀ k, dot (p k) (ε k) = 0)
    (href : dot (p j) (ε i) = 0) (hj : dot (p j) (p j) = 0)
    (hd : recoilDenom (p i) (p j) q t ≠ 0) :
    ∀ k, dot (hardMomenta p i j q t k) (hardPolarizations p ε i j q t k) = 0 := by
  intro k
  by_cases hki : k = i
  · subst k
    simpa [hardMomenta,hardPolarizations,hij] using
      polarization_transverse (p i) (p j) q (ε i) t (hε i) href hj hd
  · by_cases hkj : k = j
    · subst k
      simp [hardMomenta,hardPolarizations,Ne.symm hij,second,
        TreeSoftRecoil.dot_smul_left,hε j]
    · simpa [hardMomenta,hardPolarizations,hki,hkj] using hε k

theorem hard_at_zero {n : ℕ} (p ε : Fin n → R4) (i j : Fin n) (q : R4) :
    hardMomenta p i j q 0 = p ∧ hardPolarizations p ε i j q 0 = ε := by
  simp [hardMomenta,hardPolarizations,first,second,TreeSoftRecoil.polarization,recoilAlpha]

theorem hardMomenta_continuousAt {n : ℕ} (p : Fin n → R4) (i j : Fin n)
    (q : R4) (hpr : dot (p i) (p j) ≠ 0) : ContinuousAt (hardMomenta p i j q) 0 := by
  apply continuousAt_pi.mpr
  intro k
  by_cases hkj : k = j
  · subst k
    simpa [hardMomenta] using continuousAt_second (p i) (p j) q hpr
  · by_cases hki : k = i
    · subst k
      simpa [hardMomenta,hkj] using continuousAt_first (p i) (p j) q hpr
    · simpa [hardMomenta,hki,hkj] using
        (continuousAt_const : ContinuousAt (fun _ : ℝ => p k) 0)

theorem hardPolarizations_continuousAt {n : ℕ} (p ε : Fin n → R4) (i j : Fin n)
    (q : R4) (hpr : dot (p i) (p j) ≠ 0) :
    ContinuousAt (hardPolarizations p ε i j q) 0 := by
  apply continuousAt_pi.mpr
  intro k
  by_cases hki : k = i
  · subst k
    simpa [hardPolarizations] using continuousAt_polarization (p i) (p j) q (ε i) hpr
  · simpa [hardPolarizations,hki] using
      (continuousAt_const : ContinuousAt (fun _ : ℝ => ε k) 0)

theorem hardMomenta_tendsto {n : ℕ} (p : Fin n → R4) (i j : Fin n)
    (q : R4) (hpr : dot (p i) (p j) ≠ 0) :
    Filter.Tendsto (hardMomenta p i j q) (𝓝 0) (𝓝 p) := by
  simpa [(hard_at_zero p p i j q).1] using (hardMomenta_continuousAt p i j q hpr).tendsto

theorem hardPolarizations_tendsto {n : ℕ} (p ε : Fin n → R4) (i j : Fin n)
    (q : R4) (hpr : dot (p i) (p j) ≠ 0) :
    Filter.Tendsto (hardPolarizations p ε i j q) (𝓝 0) (𝓝 ε) := by
  simpa [(hard_at_zero p ε i j q).2] using (hardPolarizations_continuousAt p ε i j q hpr).tendsto

theorem eventually_denom_ne {n : ℕ} (p : Fin n → R4) (i j : Fin n)
    (q : R4) (hpr : dot (p i) (p j) ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), recoilDenom (p i) (p j) q t ≠ 0 := by
  have hc : ContinuousAt (recoilDenom (p i) (p j) q) 0 := by unfold recoilDenom; fun_prop
  exact hc.eventually_ne (by simpa [recoilDenom] using hpr)

def fullMomenta {n : ℕ} (p : Fin n → R4) (i j : Fin n) (q : R4) (t : ℝ) : Fin (n+1) → R4 :=
  Fin.snoc (hardMomenta p i j q t) (t • q)

def fullPolarizations {n : ℕ} (p ε : Fin n → R4) (i j : Fin n) (q E : R4) (t : ℝ) : Fin (n+1) → R4 :=
  Fin.snoc (hardPolarizations p ε i j q t) E

theorem full_conservation {n : ℕ} (p : Fin n → R4) (i j : Fin n) (hij : i ≠ j)
    (q : R4) (t : ℝ) (hcons : (∑ k, p k) = 0) : (∑ k, fullMomenta p i j q t k) = 0 := by
  rw [fullMomenta, Fin.sum_snoc, hard_conservation p i j hij q t hcons]
  exact neg_add_cancel _

theorem full_null {n : ℕ} (p : Fin n → R4) (i j : Fin n) (hij : i ≠ j)
    (q : R4) (t : ℝ) (hp : ∀ k, dot (p k) (p k) = 0) (hq : dot q q = 0)
    (hd : recoilDenom (p i) (p j) q t ≠ 0) :
    ∀ k, dot (fullMomenta p i j q t k) (fullMomenta p i j q t k) = 0 := by
  apply Fin.lastCases
  · simp [fullMomenta,TreeSoftRecoil.dot_smul_left,dot_smul_right,hq]
  · intro k
    simpa [fullMomenta] using hard_null p i j hij q t hp hq hd k

theorem full_transverse {n : ℕ} (p ε : Fin n → R4) (i j : Fin n) (hij : i ≠ j)
    (q E : R4) (t : ℝ) (hε : ∀ k, dot (p k) (ε k) = 0)
    (href : dot (p j) (ε i) = 0) (hj : dot (p j) (p j) = 0) (hE : dot q E = 0)
    (hd : recoilDenom (p i) (p j) q t ≠ 0) :
    ∀ k, dot (fullMomenta p i j q t k) (fullPolarizations p ε i j q E t k) = 0 := by
  apply Fin.lastCases
  · simp [fullMomenta,fullPolarizations,TreeSoftRecoil.dot_smul_left,hE]
  · intro k
    simpa [fullMomenta,fullPolarizations] using hard_transverse p ε i j hij q t hε href hj hd k

theorem full_at_zero {n : ℕ} (p ε : Fin n → R4) (i j : Fin n) (q E : R4) :
    fullMomenta p i j q 0 = Fin.snoc p 0 ∧
      fullPolarizations p ε i j q E 0 = Fin.snoc ε E := by
  simp only [fullMomenta,fullPolarizations,(hard_at_zero p ε i j q).1,
    (hard_at_zero p ε i j q).2,zero_smul,and_self]

theorem fullMomenta_continuousAt {n : ℕ} (p : Fin n → R4) (i j : Fin n)
    (q : R4) (hpr : dot (p i) (p j) ≠ 0) : ContinuousAt (fullMomenta p i j q) 0 := by
  apply continuousAt_pi.mpr
  apply Fin.lastCases
  · simp only [fullMomenta,Fin.snoc_last]
    fun_prop
  · intro k
    simpa only [fullMomenta,Fin.snoc_castSucc] using
      continuousAt_pi.mp (hardMomenta_continuousAt p i j q hpr) k

theorem fullPolarizations_continuousAt {n : ℕ} (p ε : Fin n → R4) (i j : Fin n)
    (q E : R4) (hpr : dot (p i) (p j) ≠ 0) :
    ContinuousAt (fullPolarizations p ε i j q E) 0 := by
  apply continuousAt_pi.mpr
  apply Fin.lastCases
  · simp only [fullPolarizations,Fin.snoc_last]
    exact continuousAt_const
  · intro k
    simpa only [fullPolarizations,Fin.snoc_castSucc] using
      continuousAt_pi.mp (hardPolarizations_continuousAt p ε i j q hpr) k

/-- The explicit finite family satisfies all conservation, nullness, and
transversality equations throughout some neighborhood of the hard limit. -/
theorem eventually_full_valid {n : ℕ} (p ε : Fin n → R4) (i j : Fin n) (hij : i ≠ j)
    (q E : R4) (hcons : (∑ k, p k) = 0) (hp : ∀ k, dot (p k) (p k) = 0)
    (hq : dot q q = 0) (hε : ∀ k, dot (p k) (ε k) = 0)
    (href : dot (p j) (ε i) = 0) (hE : dot q E = 0) (hpr : dot (p i) (p j) ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      (∑ k, fullMomenta p i j q t k) = 0 ∧
      (∀ k, dot (fullMomenta p i j q t k) (fullMomenta p i j q t k) = 0) ∧
      (∀ k, dot (fullMomenta p i j q t k) (fullPolarizations p ε i j q E t k) = 0) := by
  filter_upwards [eventually_denom_ne p i j q hpr] with t ht
  exact ⟨full_conservation p i j hij q t hcons, full_null p i j hij q t hp hq ht,
    full_transverse p ε i j hij q E t hε href (hp j) hE ht⟩

#print axioms hard_conservation
#print axioms hard_null
#print axioms hard_transverse
#print axioms hardMomenta_tendsto
#print axioms hardPolarizations_tendsto
#print axioms eventually_denom_ne
#print axioms full_conservation
#print axioms full_null
#print axioms full_transverse
#print axioms fullMomenta_continuousAt
#print axioms fullPolarizations_continuousAt
#print axioms eventually_full_valid
end Color.TreeRecoilFamily
