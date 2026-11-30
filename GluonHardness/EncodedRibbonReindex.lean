import GluonHardness.EncodedFirstReturn

/-! Executable first-return deletion in an explicitly listed target dart order.
The coordinates are old dart indices; the output contains new dart indices. -/
namespace SourceCountingReduction.EncodedRibbonReindex
open Turing.MultiTapeTM

def compile (table coordinates : List Nat) : List Nat :=
  coordinates.map (fun i=>coordinates.idxOf
    (EncodedFirstReturn.next table coordinates i table.length))

@[fun_prop] theorem compile_polytime :
    ComputableInPolyTime (fun p : List Nat × List Nat=>compile p.1 p.2)
      (encPair (encList encUnary) (encList encUnary)) (encList encUnary) := by
  unfold compile
  apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · have hn := EncodedFirstReturn.next_polytime.comp (show ComputableInPolyTime
        (fun p : (List Nat × List Nat) × Nat=>(p.1,(p.2,p.1.1.length)))
        (encPair (encPair (encList encUnary) (encList encUnary)) encUnary)
        EncodedFirstReturn.scanEncoding by fun_prop)
    fun_prop

section Correct
variable {n f : Nat} (S : Finset (Fin n)) (E : Fin f ≃ S) (coordinates : List Nat)
  (hlen : coordinates.length=f)
  (ht : ∀i : Fin f,coordinates.getD i.val 0=(E i).val.val)

include hlen ht in
theorem coordinates_mem (x : Fin n) : x.val∈coordinates ↔ x∈S := by
  constructor
  · intro hx
    obtain ⟨i,hi,h⟩ := List.mem_iff_getElem.mp hx
    have hi' : i<f := by omega
    have hh := ht ⟨i,hi'⟩
    rw [List.getD_eq_getElem _ _ hi,h] at hh
    have he : x=(E ⟨i,hi'⟩).val := Fin.ext hh
    rw [he]
    exact (E ⟨i,hi'⟩).property
  · intro hx
    have hh := ht (E.symm ⟨x,hx⟩)
    rw [Equiv.apply_symm_apply] at hh
    have hi : (E.symm ⟨x,hx⟩).val<coordinates.length := by rw [hlen]; exact (E.symm ⟨x,hx⟩).isLt
    rw [List.getD_eq_getElem _ _ hi] at hh
    exact hh ▸ List.getElem_mem hi

include hlen ht in
theorem coordinates_nodup : coordinates.Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro i j hij
  have hi : i.val<f := by rw [←hlen]; exact i.isLt
  have hj : j.val<f := by rw [←hlen]; exact j.isLt
  have h1 := ht ⟨i.val,hi⟩
  have h2 := ht ⟨j.val,hj⟩
  rw [List.getD_eq_getElem _ _ i.isLt] at h1
  rw [List.getD_eq_getElem _ _ j.isLt] at h2
  have he : E ⟨i.val,hi⟩=E ⟨j.val,hj⟩ := by
    apply Subtype.ext
    apply Fin.ext
    exact h1.symm.trans (hij.trans h2)
  exact Fin.ext (congrArg (Fin.val (n:=f)) (E.injective he))

include hlen ht in
theorem coordinates_index (i : Fin f) : coordinates.idxOf (E i).val.val=i.val := by
  have hi : i.val<coordinates.length := by rw [hlen]; exact i.isLt
  have hh := ht i
  rw [List.getD_eq_getElem _ _ hi] at hh
  rw [←hh]
  exact (coordinates_nodup S E coordinates hlen ht).idxOf_getElem _ hi

include hlen ht in
theorem compile_lookup (σ : Equiv.Perm (Fin n)) (table : List Nat)
    (hsize : table.length=n) (htable : ∀i : Fin n,table.getD i.val 0=(σ i).val)
    (i : Fin f) :
    (compile table coordinates).getD i.val 0=
      (E.symm (PermutationFirstReturn.restrict σ S (E i))).val := by
  have hi : i.val<coordinates.length := by rw [hlen]; exact i.isLt
  rw [List.getD_eq_getElem _ _ (by simpa only [compile,List.length_map] using hi)]
  simp only [compile,List.getElem_map]
  have hh := ht i
  rw [List.getD_eq_getElem _ _ hi] at hh
  rw [hh,EncodedFirstReturn.next_card_eq σ table coordinates hsize htable S
    (coordinates_mem S E coordinates hlen ht) (E i)]
  simpa only [Equiv.apply_symm_apply] using
    coordinates_index S E coordinates hlen ht (E.symm (PermutationFirstReturn.restrict σ S (E i)))

end Correct
#print axioms compile_polytime
#print axioms compile_lookup
end SourceCountingReduction.EncodedRibbonReindex
