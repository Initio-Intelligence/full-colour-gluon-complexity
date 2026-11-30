import GluonHardness.TreeJointChannelBridge
import GluonHardness.TreeSoftTheorem

/-! Fixed-ambient retained prefixes for successive physical soft boundaries. -/
noncomputable section
namespace Color.MultiSoftPrefixes
open FourGluonSeed TreeAmplitudeModel TreePartitions MultiSoftRecoil
open JointSoftRegularization Filter Topology

variable {m k : ℕ}

def embed (k : ℕ) (v : Fin k → ℝ) : Parameter m :=
  fun j => if h : j.val < k then v ⟨j.val,h⟩ else 0

def support (m k : ℕ) : Finset (Fin (4+m)) := Finset.univ.filter (fun i => i.val < 4+k)

def momenta (q : Fin m → R4) (k : ℕ) (v : Fin k → ℝ) : Fin (4+m) → R4 :=
  TreeJointChannelBridge.actualMomenta q (embed k v)

def polarizations (q : Fin m → R4) (E : Fin m → Fin 2 → R4) (k : ℕ) (v : Fin k → ℝ) :
    Fin (4+m) → Fin 2 → R4 := fullPolarizations q E (ratioEnergy (embed k v))

theorem embed_zero (k : ℕ) : embed (m:=m) k (0 : Fin k → ℝ)=0 := by
  funext j
  simp [embed]

theorem embed_continuous (k : ℕ) : Continuous (embed (m:=m) k) := by
  apply continuous_pi
  intro j
  by_cases hj : j.val<k
  · simpa only [embed,dif_pos hj] using (continuous_apply (⟨j.val,hj⟩ : Fin k))
  · simpa only [embed,dif_neg hj] using (continuous_const : Continuous (fun _ : Fin k → ℝ => (0 : ℝ)))

/-- Setting the newest ratio to zero gives exactly the preceding retained prefix. -/
theorem embed_snoc_zero (v : Fin k → ℝ) : embed (m:=m) (k+1) (Fin.snoc v 0)=embed k v := by
  funext j
  by_cases hj : j.val<k
  · have hj' : j.val<k+1 := by omega
    simp only [embed,hj,hj',dif_pos]
    have hf : (⟨j.val,hj'⟩ : Fin (k+1))=Fin.castSucc (⟨j.val,hj⟩ : Fin k) := Fin.ext rfl
    rw [hf,Fin.snoc_castSucc]
  · by_cases hj' : j.val<k+1
    · have he : j.val=k := by omega
      simp only [embed,hj,hj',dif_pos,dite_false]
      have hf : (⟨j.val,hj'⟩ : Fin (k+1))=Fin.last k := Fin.ext he
      rw [hf,Fin.snoc_last]
    · simp only [embed,hj,hj',dite_false]

theorem momenta_snoc_zero (q : Fin m → R4) (v : Fin k → ℝ) :
    momenta q (k+1) (Fin.snoc v 0)=momenta q k v := by rw [momenta,embed_snoc_zero]; rfl

theorem polarizations_snoc_zero (q : Fin m → R4) (E : Fin m → Fin 2 → R4) (v : Fin k → ℝ) :
    polarizations q E (k+1) (Fin.snoc v 0)=polarizations q E k v := by rw [polarizations,embed_snoc_zero]; rfl

theorem ratioEnergy_embed (v : Fin k → ℝ) (i : Fin m) (hi : i.val<k) :
    ratioEnergy (embed k v) i=ratioEnergy v ⟨i.val,hi⟩ := by
  unfold ratioEnergy
  apply Finset.prod_bij (fun j hj => (⟨j.val,by have hh:=Finset.mem_Iic.mp hj; omega⟩ : Fin k))
  · intro j hj
    exact Finset.mem_Iic.mpr (by have hh:=Finset.mem_Iic.mp hj; omega)
  · intro a ha b hb he
    exact Fin.ext (congrArg (fun x : Fin k => x.val) he)
  · intro j hj
    have hjm : j.val<m := by
      have hh:=Finset.mem_Iic.mp hj
      change j.val ≤ i.val at hh
      omega
    refine ⟨⟨j.val,hjm⟩,Finset.mem_Iic.mpr ?_,?_⟩
    · have hh:=Finset.mem_Iic.mp hj
      change j.val ≤ i.val at hh
      exact hh
    · rfl
  · intro j hj
    have hjk : j.val<k := by have hh:=Finset.mem_Iic.mp hj; omega
    simp only [embed,hjk,dif_pos]

theorem ratioEnergy_embed_inactive (v : Fin k → ℝ) (i : Fin m) (hi : k ≤ i.val) :
    ratioEnergy (embed k v) i=0 := by
  let j : Fin m := ⟨k,by omega⟩
  apply Finset.prod_eq_zero (i := j)
  · exact Finset.mem_Iic.mpr hi
  · simp [embed,j]

theorem ratioEnergy_last (v : Fin k → ℝ) (u : ℝ) :
    ratioEnergy (Fin.snoc v u) (Fin.last k) = (∏ j, v j)*u := by
  unfold ratioEnergy
  have he : Finset.Iic (Fin.last k)=Finset.univ := by
    ext i
    simp only [Finset.mem_Iic,Finset.mem_univ,iff_true]
    exact Fin.le_last i
  rw [he,Fin.prod_univ_castSucc]
  simp

/-- The newest actual soft momentum has scale u times the product of retained ratios. -/
theorem newest_momentum (q : Fin m → R4) (hk : k<m) (v : Fin k → ℝ) (u : ℝ) :
    momenta q (k+1) (Fin.snoc v u) (RealDirectionGeneric.softLabel m ⟨k,hk⟩)=
      ((∏ j, v j)*u) • q ⟨k,hk⟩ := by
  simp only [momenta,TreeJointChannelBridge.actualMomenta,fullMomenta,Function.comp_apply,
    RealDirectionGeneric.softLabel,Equiv.symm_apply_apply,MultiSoftRecoil.momenta]
  rw [ratioEnergy_embed _ _ (by change k < k+1; omega)]
  have hf : (⟨k,by omega⟩ : Fin (k+1))=Fin.last k := rfl
  rw [hf,ratioEnergy_last]

theorem inactive_momentum (q : Fin m → R4) (v : Fin k → ℝ) (i : Fin m) (hi : k ≤ i.val) :
    momenta q k v (RealDirectionGeneric.softLabel m i)=0 := by
  simp only [momenta,TreeJointChannelBridge.actualMomenta,fullMomenta,Function.comp_apply,
    RealDirectionGeneric.softLabel,Equiv.symm_apply_apply,MultiSoftRecoil.momenta]
  rw [ratioEnergy_embed_inactive v i hi,zero_smul]

theorem newest_polarization (q : Fin m → R4) (E : Fin m → Fin 2 → R4) (hk : k<m)
    (v : Fin k → ℝ) (u : ℝ) (a : Fin 2) :
    polarizations q E (k+1) (Fin.snoc v u) (RealDirectionGeneric.softLabel m ⟨k,hk⟩) a=E ⟨k,hk⟩ a := by
  simp only [polarizations,fullPolarizations,Function.comp_apply,RealDirectionGeneric.softLabel,
    Equiv.symm_apply_apply,MultiSoftRecoil.polarizations]

theorem support_succ (hk : k<m) : support m (k+1)=insert (RealDirectionGeneric.softLabel m ⟨k,hk⟩) (support m k) := by
  ext i
  simp only [support,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
  constructor
  · intro hi
    by_cases he : i.val=4+k
    · left
      exact Fin.ext he
    · right
      omega
  · intro hi
    rcases hi with rfl | hi
    · change 4+k<4+(k+1)
      omega
    · omega

theorem newest_not_mem (hk : k<m) : RealDirectionGeneric.softLabel m ⟨k,hk⟩ ∉ support m k := by
  simp [support,RealDirectionGeneric.softLabel]

theorem support_card (hk : k≤m) : (support m k).card=4+k := by
  by_cases he : k=m
  · subst k
    have hs : support m m=Finset.univ := by ext i; simp [support]
    rw [hs,Finset.card_univ,Fintype.card_fin]
  · have hlt : k<m := by omega
    let x : Fin (4+m) := ⟨4+k,by omega⟩
    have hs : support m k=Finset.Iio x := by ext i; simp [support,x]; rfl
    rw [hs,Fin.card_Iio]

theorem prefix_conservation (q : Fin m → R4) (v : Fin k → ℝ) :
    (∑ i, momenta q k v i)=0 := full_conservation q _

#print axioms embed_snoc_zero
#print axioms ratioEnergy_embed
#print axioms newest_momentum
#print axioms support_succ
#print axioms support_card
end Color.MultiSoftPrefixes
