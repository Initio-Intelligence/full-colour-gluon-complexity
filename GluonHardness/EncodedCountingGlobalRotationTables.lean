import GluonHardness.EncodedCountingGlobalRotation

/-! Generic checked finite permutation-table operations used by the executed
rotation program. Linear inverse lookup is proved from exact table contents. -/
namespace EncodedCountingGlobalRotationTables
open EncodedCountingColorMixerStripArithmetic
set_option maxHeartbeats 500000

theorem number_swap {A : Type*} [DecidableEq A] (code : A → Nat) (hc : Function.Injective code)
    (a b d : A) : code (Equiv.swap a b d)=swapNumber (code a) (code b) (code d) := by
  by_cases ha : d=a
  · subst d
    simp [swapNumber]
  · by_cases hb : d=b
    · subst d
      simp [swapNumber,hc.ne ha]
    · simp [Equiv.swap_apply_of_ne_of_ne ha hb,swapNumber,hc.ne ha,hc.ne hb]

theorem table_eq {A : Type*} {n : Nat} (code : A ≃ Fin n) (σ : Equiv.Perm A) (table : List Nat)
    (hl : table.length=n) (ht : ∀d,table.getD (code d).val 0=(code (σ d)).val) :
    table=List.ofFn (fun i : Fin n=>(code (σ (code.symm i))).val) := by
  apply List.ext_getElem
  · simpa using hl
  · intro i hi hj
    have hin : i<n := by omega
    have h := ht (code.symm ⟨i,hin⟩)
    simp only [Equiv.apply_symm_apply] at h
    rw [List.getElem_eq_getD 0]
    simpa only [List.getElem_ofFn] using h

theorem idxOf_ofFn {A : Type*} [BEq A] [LawfulBEq A] {n : Nat} (f : Fin n → A)
    (hf : Function.Injective f) (i : Fin n) : (List.ofFn f).idxOf (f i)=i.val := by
  have h := (List.nodup_ofFn.mpr hf).idxOf_getElem i.val (by simpa using i.isLt)
  simpa only [List.getElem_ofFn] using h

theorem inverse_lookup {A : Type*} {n : Nat} (code : A ≃ Fin n) (σ : Equiv.Perm A) (table : List Nat)
    (hl : table.length=n) (ht : ∀d,table.getD (code d).val 0=(code (σ d)).val) (d : A) :
    table.idxOf (code d).val=(code (σ.symm d)).val := by
  rw [table_eq code σ table hl ht]
  have hi : Function.Injective (fun i : Fin n=>(code (σ (code.symm i))).val) :=
    Fin.val_injective.comp (code.injective.comp (σ.injective.comp code.symm.injective))
  have h := idxOf_ofFn _ hi (code (σ.symm d))
  simpa only [Equiv.symm_apply_apply,Equiv.apply_symm_apply] using h

end EncodedCountingGlobalRotationTables
