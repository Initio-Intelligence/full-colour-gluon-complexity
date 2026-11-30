import GluonHardness.TreeSoftRecoil
import GluonHardness.TreeCurrentContinuity

/-! The candidate's explicit rational two-incoming recoil for any number of soft
legs. All momenta are outgoing; coupling and polarization sums are separate. -/
noncomputable section
namespace Color.MultiSoftRecoil
open FourGluonSeed TreeAmplitudeModel TreeSoftRecoil TreeCurrentContinuity Filter Topology
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

def ell : R4 := ![1,0,1,0]
def base : R4 := ![2,0,0,0]

def incomingFirst (Q : R4) : R4 := (dot Q Q/(2*dot Q ell)) • ell

def incomingSecond (Q : R4) : R4 := Q-incomingFirst Q

def totalOutgoing {m : ℕ} (q : Fin m → R4) (e : Fin m → ℝ) : R4 :=
  base + ∑ i, e i • q i

/-- Four seed legs plus m retained soft legs, represented by their actual disjoint labels. -/
def momenta {m : ℕ} (q : Fin m → R4) (e : Fin m → ℝ) : Fin 4 ⊕ Fin m → R4
  | .inl a => if a=0 then -incomingFirst (totalOutgoing q e)
      else if a=1 then -incomingSecond (totalOutgoing q e) else momentum a
  | .inr i => e i • q i

theorem ell_null : dot ell ell = 0 := by norm_num [dot,ell]

theorem incomingFirst_null (Q : R4) : dot (incomingFirst Q) (incomingFirst Q) = 0 := by
  simp only [incomingFirst,dot_smul_left,dot_smul_right,ell_null,mul_zero]

theorem incomingSecond_null (Q : R4) (hQ : dot Q ell ≠ 0) :
    dot (incomingSecond Q) (incomingSecond Q) = 0 := by
  simp only [incomingSecond,incomingFirst,dot_sub_left,dot_sub_right,dot_smul_left,
    dot_smul_right,ell_null,dot_comm ell Q,mul_zero,sub_zero]
  field_simp
  ring

theorem incoming_sum (Q : R4) : incomingFirst Q+incomingSecond Q=Q := by
  simp only [incomingSecond]
  abel

theorem base_incoming : incomingFirst base = -momentum 0 ∧ incomingSecond base = -momentum 1 := by
  constructor <;> funext μ <;> fin_cases μ <;>
    norm_num [incomingFirst,incomingSecond,base,ell,momentum,dot]

theorem seed_at_zero {m : ℕ} (q : Fin m → R4) (i : Fin 4) :
    momenta q 0 (.inl i) = momentum i := by
  have hb : totalOutgoing q 0 = base := by simp [totalOutgoing]
  simp only [momenta,hb]
  split_ifs with h0 h1
  · subst i; rw [base_incoming.1,neg_neg]
  · subst i; rw [base_incoming.2,neg_neg]
  · rfl

theorem soft_at_zero {m : ℕ} (q : Fin m → R4) (i : Fin m) :
    momenta q 0 (.inr i) = 0 := by simp [momenta]

theorem conservation {m : ℕ} (q : Fin m → R4) (e : Fin m → ℝ) :
    (∑ i, momenta q e i) = 0 := by
  rw [Fintype.sum_sum_type]
  have hh : (∑ i : Fin 4, momenta q e (.inl i)) =
      -incomingFirst (totalOutgoing q e)-incomingSecond (totalOutgoing q e)+base := by
    simp only [Fin.sum_univ_succ,momenta]
    norm_num
    funext μ
    fin_cases μ <;> simp [momentum,base,Matrix.vecHead,Matrix.vecTail] <;> ring
  rw [hh]
  change -incomingFirst (totalOutgoing q e)-incomingSecond (totalOutgoing q e)+base+
    (∑ i, e i • q i) = 0
  rw [show -incomingFirst (totalOutgoing q e)-incomingSecond (totalOutgoing q e) =
    -totalOutgoing q e by rw [sub_eq_add_neg,← neg_add,incoming_sum]]
  unfold totalOutgoing
  abel

theorem all_null {m : ℕ} (q : Fin m → R4) (e : Fin m → ℝ)
    (hq : ∀ i, dot (q i) (q i)=0) (hQ : dot (totalOutgoing q e) ell ≠ 0)
    (i : Fin 4 ⊕ Fin m) : dot (momenta q e i) (momenta q e i)=0 := by
  cases i with
  | inl a =>
    simp only [momenta]
    split_ifs with h0 h1
    · simpa [dot,Pi.neg_apply] using incomingFirst_null (totalOutgoing q e)
    · simpa [dot,Pi.neg_apply] using incomingSecond_null (totalOutgoing q e) hQ
    · exact momentum_null a
  | inr i => simp only [momenta,dot_smul_left,dot_smul_right,hq i,mul_zero]

theorem incomingFirst_continuousAt (Q : ℝ → R4) (hQ : ContinuousAt Q 0)
    (hn : dot (Q 0) ell ≠ 0) : ContinuousAt (fun t => incomingFirst (Q t)) 0 := by
  exact ((continuousAt_dot Q Q 0 hQ hQ).div
    (continuousAt_const.mul (continuousAt_dot Q (fun _ => ell) 0 hQ continuousAt_const))
    (mul_ne_zero (by norm_num) hn)).smul continuousAt_const

theorem incomingSecond_continuousAt (Q : ℝ → R4) (hQ : ContinuousAt Q 0)
    (hn : dot (Q 0) ell ≠ 0) : ContinuousAt (fun t => incomingSecond (Q t)) 0 := by
  exact hQ.sub (incomingFirst_continuousAt Q hQ hn)

/-- A rational reference-gauge transport for a varying null leg, with a fixed
null reference. Exact pairing preservation requires the stated reference condition. -/
def transported (P : R4) (B : R4) : R4 := B-(dot P B/dot P ell) • ell

theorem transported_transverse (P B : R4) (hP : dot P ell ≠ 0) :
    dot P (transported P B)=0 := by
  simp only [transported,dot_sub_right,dot_smul_right]
  field_simp
  ring

theorem transported_pairing (P B C : R4) (hB : dot ell B=0) (hC : dot ell C=0) :
    dot (transported P B) (transported P C) = dot B C := by
  simp only [transported,dot_sub_left,dot_sub_right,dot_smul_left,dot_smul_right,
    dot_comm B ell,hB,hC,ell_null,mul_zero,sub_zero]

theorem transported_at_base (P B : R4) (hB : dot P B=0) : transported P B=B := by
  simp [transported,hB]



theorem totalOutgoing_continuousAt {m : ℕ} (q : Fin m → R4)
    (e : ℝ → Fin m → ℝ) (he : ContinuousAt e 0) :
    ContinuousAt (fun t => totalOutgoing q (e t)) 0 := by
  exact continuousAt_const.add (continuousAt_sum Finset.univ _ 0
    (fun i _ => (continuousAt_pi.mp he i).smul continuousAt_const))

theorem recoil_denominator_at_zero {m : ℕ} (q : Fin m → R4)
    (e : ℝ → Fin m → ℝ) (he : e 0=0) : dot (totalOutgoing q (e 0)) ell = 2 := by
  simp [he,totalOutgoing,base,ell,dot]

theorem momenta_continuousAt {m : ℕ} (q : Fin m → R4)
    (e : ℝ → Fin m → ℝ) (he : ContinuousAt e 0) (he0 : e 0=0) :
    ContinuousAt (fun t => momenta q (e t)) 0 := by
  have hQ := totalOutgoing_continuousAt q e he
  have hn : dot (totalOutgoing q (e 0)) ell ≠ 0 := by rw [recoil_denominator_at_zero q e he0]; norm_num
  apply continuousAt_pi.mpr
  intro i
  cases i with
  | inl a =>
    simp only [momenta]
    split_ifs
    · exact (incomingFirst_continuousAt _ hQ hn).neg
    · exact (incomingSecond_continuousAt _ hQ hn).neg
    · exact continuousAt_const
  | inr i => exact (continuousAt_pi.mp he i).smul continuousAt_const

theorem eventually_recoil_denominator {m : ℕ} (q : Fin m → R4)
    (e : ℝ → Fin m → ℝ) (he : ContinuousAt e 0) (he0 : e 0=0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), dot (totalOutgoing q (e t)) ell ≠ 0 := by
  exact (continuousAt_dot _ _ 0 (totalOutgoing_continuousAt q e he) continuousAt_const).eventually_ne
    (by rw [recoil_denominator_at_zero q e he0]; norm_num)

/-- A physical two-vector basis is retained on every leg; only the second
incoming leg needs reference-gauge transport. -/
def polarizations {m : ℕ} (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (e : Fin m → ℝ) : (Fin 4 ⊕ Fin m) → Fin 2 → R4
  | .inl i, a => if i=1 then transported (incomingSecond (totalOutgoing q e)) (polarization i a)
      else polarization i a
  | .inr i, a => E i a

theorem seed_reference_transverse (i : Fin 4) (hi : i=0 ∨ i=1) (a : Fin 2) :
    dot ell (polarization i a)=0 := by
  rcases hi with rfl | rfl <;> fin_cases a <;> norm_num [dot,ell,FourGluonSeed.polarization]

theorem incomingSecond_reference (Q : R4) : dot (incomingSecond Q) ell=dot Q ell := by
  simp only [incomingSecond,incomingFirst,dot_sub_left,dot_smul_left,ell_null,mul_zero,sub_zero]

theorem polarizations_transverse {m : ℕ} (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (e : Fin m → ℝ) (hE : ∀ i a, dot (q i) (E i a)=0)
    (hQ : dot (totalOutgoing q e) ell ≠ 0) (i : Fin 4 ⊕ Fin m) (a : Fin 2) :
    dot (momenta q e i) (polarizations q E e i a)=0 := by
  cases i with
  | inl i =>
    by_cases h0 : i=0
    · subst i
      simp only [momenta,polarizations,show (0 : Fin 4) ≠ 1 by decide,if_false,ite_true]
      have hh := seed_reference_transverse 0 (Or.inl rfl) a
      have hneg : dot (-incomingFirst (totalOutgoing q e)) (FourGluonSeed.polarization 0 a) =
          -dot (incomingFirst (totalOutgoing q e)) (FourGluonSeed.polarization 0 a) := by
        simp only [dot,Pi.neg_apply]
        ring
      rw [hneg,incomingFirst,dot_smul_left,hh,mul_zero,neg_zero]
    · by_cases h1 : i=1
      · subst i
        simp only [momenta,polarizations,h0,if_false,ite_true]
        have hh := transported_transverse (incomingSecond (totalOutgoing q e)) (polarization 1 a)
          (by rwa [incomingSecond_reference])
        simp only [dot,Pi.neg_apply] at hh ⊢
        nlinarith
      · simp only [momenta,polarizations,h0,h1,if_false]
        exact polarization_transverse i a
  | inr i => simp only [momenta,polarizations,dot_smul_left,hE i a,mul_zero]

theorem polarizations_orthonormal {m : ℕ} (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (e : Fin m → ℝ) (hE : ∀ i a b, dot (E i a) (E i b)=if a=b then -1 else 0)
    (i : Fin 4 ⊕ Fin m) (a b : Fin 2) :
    dot (polarizations q E e i a) (polarizations q E e i b)=if a=b then -1 else 0 := by
  cases i with
  | inl i =>
    by_cases hi : i=1
    · subst i
      simp only [polarizations,ite_true]
      rw [transported_pairing _ _ _ (seed_reference_transverse 1 (Or.inr rfl) a)
        (seed_reference_transverse 1 (Or.inr rfl) b)]
      exact polarization_orthonormal 1 a b
    · simpa only [polarizations,hi,if_false] using polarization_orthonormal i a b
  | inr i => exact hE i a b

/-- The original tree model uses Fin labels; this is the explicit finite reindexing. -/
def fullMomenta {m : ℕ} (q : Fin m → R4) (e : Fin m → ℝ) : Fin (4+m) → R4 :=
  momenta q e ∘ finSumFinEquiv.symm

theorem full_conservation {m : ℕ} (q : Fin m → R4) (e : Fin m → ℝ) :
    (∑ i, fullMomenta q e i)=0 := by
  unfold fullMomenta
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp]
  exact conservation q e

theorem full_null {m : ℕ} (q : Fin m → R4) (e : Fin m → ℝ)
    (hq : ∀ i, dot (q i) (q i)=0) (hQ : dot (totalOutgoing q e) ell ≠ 0)
    (i : Fin (4+m)) : dot (fullMomenta q e i) (fullMomenta q e i)=0 :=
  all_null q e hq hQ _


theorem transported_continuousAt (P : ℝ → R4) (B : R4) (hP : ContinuousAt P 0)
    (hn : dot (P 0) ell ≠ 0) : ContinuousAt (fun t => transported (P t) B) 0 := by
  exact continuousAt_const.sub (((continuousAt_dot P (fun _ => B) 0 hP continuousAt_const).div
    (continuousAt_dot P (fun _ => ell) 0 hP continuousAt_const) hn).smul continuousAt_const)

theorem polarizations_continuousAt {m : ℕ} (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (e : ℝ → Fin m → ℝ) (he : ContinuousAt e 0) (he0 : e 0=0) :
    ContinuousAt (fun t => polarizations q E (e t)) 0 := by
  have hQ := totalOutgoing_continuousAt q e he
  have hn : dot (totalOutgoing q (e 0)) ell ≠ 0 := by rw [recoil_denominator_at_zero q e he0]; norm_num
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro a
  cases i with
  | inl i =>
    by_cases hi : i=1
    · simp only [polarizations,hi,ite_true]
      exact transported_continuousAt _ _ (incomingSecond_continuousAt _ hQ hn)
        (by rwa [incomingSecond_reference])
    · simp only [polarizations,hi,if_false]
      exact continuousAt_const
  | inr i => exact continuousAt_const

def fullPolarizations {m : ℕ} (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (e : Fin m → ℝ) : Fin (4+m) → Fin 2 → R4 := polarizations q E e ∘ finSumFinEquiv.symm

theorem full_polarizations_transverse {m : ℕ} (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (e : Fin m → ℝ) (hE : ∀ i a, dot (q i) (E i a)=0)
    (hQ : dot (totalOutgoing q e) ell ≠ 0) (i : Fin (4+m)) (a : Fin 2) :
    dot (fullMomenta q e i) (fullPolarizations q E e i a)=0 :=
  polarizations_transverse q E e hE hQ _ a

theorem full_polarizations_orthonormal {m : ℕ} (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (e : Fin m → ℝ) (hE : ∀ i a b, dot (E i a) (E i b)=if a=b then -1 else 0)
    (i : Fin (4+m)) (a b : Fin 2) :
    dot (fullPolarizations q E e i a) (fullPolarizations q E e i b)=if a=b then -1 else 0 :=
  polarizations_orthonormal q E e hE _ a b

theorem fullMomenta_continuousAt {m : ℕ} (q : Fin m → R4)
    (e : ℝ → Fin m → ℝ) (he : ContinuousAt e 0) (he0 : e 0=0) :
    ContinuousAt (fun t => fullMomenta q (e t)) 0 := by
  exact continuousAt_pi.mpr (fun i => continuousAt_pi.mp (momenta_continuousAt q e he he0) _)

theorem fullPolarizations_continuousAt {m : ℕ} (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (e : ℝ → Fin m → ℝ) (he : ContinuousAt e 0) (he0 : e 0=0) :
    ContinuousAt (fun t => fullPolarizations q E (e t)) 0 := by
  exact continuousAt_pi.mpr (fun i => continuousAt_pi.mp (polarizations_continuousAt q E e he he0) _)

/-- Literal hierarchical ratio coordinates used by the candidate construction. -/
def ratioEnergy {m : ℕ} (t : Fin m → ℝ) (i : Fin m) : ℝ := ∏ j ∈ Finset.Iic i, t j

theorem ratioEnergy_diagonal {m : ℕ} (t : ℝ) (i : Fin m) :
    ratioEnergy (fun _ => t) i=t^(i.val+1) := by
  simp [ratioEnergy,Fin.card_Iic]

theorem ratioEnergy_zero {m : ℕ} : ratioEnergy (0 : Fin m → ℝ)=0 := by
  funext i
  rw [show (0 : Fin m → ℝ) = (fun _ => 0) from rfl,ratioEnergy_diagonal]
  simp

#print axioms conservation
#print axioms all_null
#print axioms seed_at_zero
#print axioms transported_pairing
#print axioms momenta_continuousAt
#print axioms polarizations_transverse
#print axioms polarizations_orthonormal
#print axioms full_conservation
#print axioms full_polarizations_transverse
#print axioms full_polarizations_orthonormal
#print axioms fullPolarizations_continuousAt
#print axioms ratioEnergy_diagonal
end Color.MultiSoftRecoil
