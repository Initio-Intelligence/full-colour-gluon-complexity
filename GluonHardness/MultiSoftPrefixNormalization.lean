import GluonHardness.MultiSoftPrefixes

/-! Exact products of physical soft energies on ratio prefixes. -/
noncomputable section
namespace Color.MultiSoftPrefixNormalization
open MultiSoftRecoil JointSoftRegularization
variable {k : ℕ}

def energyProduct (v : Fin k → ℝ) : ℝ := ∏ i, ratioEnergy v i

theorem ratioEnergy_snoc (v : Fin k → ℝ) (u : ℝ) (i : Fin k) :
    ratioEnergy (Fin.snoc v u) i.castSucc=ratioEnergy v i := by
  unfold ratioEnergy
  apply Finset.prod_bij (fun j hj => (⟨j.val,by have hh:=Finset.mem_Iic.mp hj; change j.val ≤ i.val at hh; omega⟩ : Fin k))
  · intro j hj
    exact Finset.mem_Iic.mpr (by have hh:=Finset.mem_Iic.mp hj; change j.val ≤ i.val at hh; exact hh)
  · intro a ha b hb he
    exact Fin.ext (congrArg (fun x : Fin k => x.val) he)
  · intro j hj
    refine ⟨j.castSucc,Finset.mem_Iic.mpr (by have hh:=Finset.mem_Iic.mp hj; change j.val ≤ i.val; exact hh),rfl⟩
  · intro j hj
    have hjk : j.val<k := by have hh:=Finset.mem_Iic.mp hj; change j.val ≤ i.val at hh; omega
    have he : j=Fin.castSucc (⟨j.val,hjk⟩ : Fin k) := Fin.ext rfl
    conv_lhs => rw [he,Fin.snoc_castSucc]

theorem energyProduct_snoc (v : Fin k → ℝ) (u : ℝ) :
    energyProduct (Fin.snoc v u)=energyProduct v*((∏ i,v i)*u) := by
  unfold energyProduct
  rw [Fin.prod_univ_castSucc]
  simp only [ratioEnergy_snoc,MultiSoftPrefixes.ratioEnergy_last]

theorem energyProduct_zero : energyProduct (0 : Fin 0 → ℝ)=1 := by simp [energyProduct]

theorem energyProduct_nonzero (v : Fin k → ℝ) (hv : v ∈ offAxes k) : energyProduct v≠0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => hv j))

theorem monomial_allowance_eq (v : Fin k → ℝ) :
    monomial (fun j : Fin k => (k : ℤ)-j.val) v=∏j,v j^(k-j.val) := by
  apply Finset.prod_congr rfl
  intro j _
  have he : (k : ℤ)-j.val=((k-j.val : ℕ) : ℤ) := by omega
  dsimp only
  rw [he,zpow_natCast]

theorem energyProduct_eq_powers (v : Fin k → ℝ) : energyProduct v=∏j,v j^(k-j.val) := by
  induction k with
  | zero => simp [energyProduct]
  | succ k ih =>
    rw [← Fin.snoc_init_self v,energyProduct_snoc,ih,Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.coe_castSucc,Fin.val_last,Nat.add_sub_cancel_left,pow_one]
    have hp : (∏ j : Fin k, (Fin.init v j)^(k+1-j.val))=
        (∏ j : Fin k, (Fin.init v j)^(k-j.val))*(∏ j : Fin k, Fin.init v j) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      rw [show k+1-j.val=(k-j.val)+1 by omega,pow_succ]
    rw [hp]
    ring

theorem energyProduct_eq_monomial (v : Fin k → ℝ) :
    energyProduct v=monomial (fun j : Fin k => (k : ℤ)-j.val) v := by
  rw [monomial_allowance_eq,energyProduct_eq_powers]

#print axioms energyProduct_snoc
#print axioms energyProduct_eq_monomial
end Color.MultiSoftPrefixNormalization
