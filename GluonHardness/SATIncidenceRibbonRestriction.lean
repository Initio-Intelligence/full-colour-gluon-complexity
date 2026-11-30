import GluonHardness.CNFOrderedRibbonCompilerSource

/-! Restrict a finite permutation that preserves one product coordinate. These
restrictions recover genuine vertex rotations; no Euler premise is introduced. -/
noncomputable section
namespace SourceCountingReduction.SATIncidenceRibbon
open ClauseRibbon CoalitionRibbonSplice
variable {A B : Type*} [Fintype A] [Fintype B]

theorem inverse_snd (σ : Equiv.Perm (A × B)) (h : ∀d,(σ d).2=d.2) (d : A × B) :
    (σ.symm d).2=d.2 := by simpa only [Equiv.apply_symm_apply] using (h (σ.symm d)).symm

def restrictSnd (σ : Equiv.Perm (A × B)) (h : ∀d,(σ d).2=d.2) (b : B) : Equiv.Perm A where
  toFun a := (σ (a,b)).1
  invFun a := (σ.symm (a,b)).1
  left_inv a := by
    have he : ((σ (a,b)).1,b)=σ (a,b) := Prod.ext rfl (h (a,b)).symm
    change (σ.symm ((σ (a,b)).1,b)).1=a
    rw [he,Equiv.symm_apply_apply]
  right_inv a := by
    have he : ((σ.symm (a,b)).1,b)=σ.symm (a,b) := Prod.ext rfl (inverse_snd σ h (a,b)).symm
    change (σ ((σ.symm (a,b)).1,b)).1=a
    rw [he,Equiv.apply_symm_apply]

theorem restrictSnd_step (σ : Equiv.Perm (A × B)) (h : ∀d,(σ d).2=d.2) (b : B) (a : A) :
    (restrictSnd σ h b a,b)=σ (a,b) := Prod.ext rfl (h (a,b)).symm

theorem restrictSnd_power (σ : Equiv.Perm (A × B)) (h : ∀d,(σ d).2=d.2)
    (b : B) (a : A) (k : Nat) : (((restrictSnd σ h b)^k) a,b)=(σ^k) (a,b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,restrictSnd_step,ih,pow_succ',Equiv.Perm.mul_apply]

theorem restrictSnd_sameCycle (σ : Equiv.Perm (A × B)) (h : ∀d,(σ d).2=d.2)
    (b : B) (a c : A) : (restrictSnd σ h b).SameCycle a c ↔ σ.SameCycle (a,b) (c,b) := by
  constructor
  · exact sameCycle_map (restrictSnd σ h b) σ (fun a=>(a,b)) (restrictSnd_step σ h b)
  · intro hc
    obtain ⟨k,hk⟩ := hc.exists_nat_pow_eq
    have he : ((restrictSnd σ h b)^k) a=c := by
      have hh := restrictSnd_power σ h b a k
      rw [hk] at hh
      exact congrArg Prod.fst hh
    simpa only [he] using (Equiv.Perm.SameCycle.refl (restrictSnd σ h b) a).pow_right (n:=k)

theorem incidence_eq (σ : Equiv.Perm (A × Fin 2)) (h : ∀d,(σ d).2=d.2) :
    incidenceRotation (restrictSnd σ h 0) (restrictSnd σ h 1)=σ := by
  apply Equiv.ext
  rintro ⟨a,s⟩
  have hs : s=0 ∨ s=1 := by omega
  rcases hs with rfl|rfl
  · exact restrictSnd_step σ h 0 a
  · exact restrictSnd_step σ h 1 a

/-- A three-element vertex orbit has exactly the two cyclic orientations. -/
theorem threeCycle_orientation (q : Equiv.Perm (Fin 3))
    (h : ∀p,q p≠p) : ∃ b : Bool,q=clauseNext b := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have h01 := q.injective.ne (show (0 : Fin 3)≠1 by decide)
  have h02 := q.injective.ne (show (0 : Fin 3)≠2 by decide)
  have h12 := q.injective.ne (show (1 : Fin 3)≠2 by decide)
  have hcases : (q 0=1 ∧ q 1=2 ∧ q 2=0) ∨ (q 0=2 ∧ q 1=0 ∧ q 2=1) := by omega
  rcases hcases with hq|hq
  · refine ⟨false,?_⟩
    apply Equiv.ext
    intro p
    fin_cases p <;> simp_all [clauseNext]
  · refine ⟨true,?_⟩
    apply Equiv.ext
    intro p
    fin_cases p <;> simp_all [clauseNext]

#print axioms restrictSnd_sameCycle
#print axioms threeCycle_orientation
end SourceCountingReduction.SATIncidenceRibbon
