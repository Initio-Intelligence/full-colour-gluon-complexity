import GluonHardness.PhysicalRankKernelCost

namespace Color.FlatReadoutAddress
open Turing.MultiTapeTM PhysicalRadixAddress InclusiveArrayAmplitude
abbrev Args := List ℕ × ℕ
abbrev enc := encPair (encList encNat) encUnary

def address (x : Args) :=
  ((List.range x.1.length).map (fun i => if i=x.2 then 0 else (x.1.getD i 0+1)*17^i)).sum

def digits {n} (c : Fin n → Fin 16) := List.ofFn (fun i => (c i).val)

theorem address_correct {n} (r : Fin n) (c : Fin n → Fin 16) :
    address (digits c,r.val)=(index n (rootWord r c)).val := by
  unfold address; rw [index_sum]
  simp only [digits,List.length_ofFn]
  have hr : (List.finRange n).map Fin.val=List.range n := by apply List.ext_getElem <;> simp
  rw [←hr,List.map_map,←List.ofFn_eq_map,List.sum_ofFn]
  simp only [Function.comp_apply]
  apply Finset.sum_congr rfl; intro i _
  rw [List.getD_ofFn_of_lt _ i.isLt]
  by_cases h : i=r
  · subst i; simp [rootWord,digit]
  · simp [rootWord,digit,h,show i.val≠r.val from fun hv => h (Fin.ext hv)]

theorem address_time : ComputableInPolyTime address enc encNat := by
  apply ComputableInPolyTime.of_tidy
  apply ComputableTidilyInPolyTime.binary_sum.comp
  apply ComputableTidilyInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · have hget : ComputableTidilyInPolyTime
        (fun x : Args×ℕ => x.1.1.getD x.2 0) (encPair enc encUnary) encNat := by fun_prop
    fun_prop

theorem digits_length {n} (c : Fin n → Fin 16) : ((encList encNat) (digits c)).length≤9*n := by
  have h := length_encList_le encNat (digits c) (b:=4) (by
    intro a ha; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    simpa [encNat_apply,←Nat.size_eq_bits_len] using (Nat.size_le.mpr (show (c i).val<2^4 from (c i).isLt)))
  simpa [digits,Nat.mul_comm] using h

theorem pointer_size {n} (r : Fin n) (c : Fin n → Fin 16) : (enc (digits c,r.val)).length≤20*(n+1) := by
  have hd := digits_length c; have hr := r.isLt
  simp only [enc,length_encPair,encUnary_apply,List.length_replicate]; omega

abbrev planEnc := encPair encNat (encPair encNat encNat)
def plan (x : Args) :=
  let d := x.1.getD x.2 0
  (address x,d/8,d%8)

theorem plan_time : ComputableInPolyTime plan enc planEnc := by
  have hd : ComputableInPolyTime (fun x : Args => x.1.getD x.2 0) enc encNat := by fun_prop
  unfold plan; dsimp only
  exact address_time.prod ((ComputableInPolyTime.binary_div.comp (hd.prod (.const 8))).prod
    (ComputableInPolyTime.binary_mod.comp (hd.prod (.const 8))))

theorem plan_correct {n} (r : Fin n) (c : Fin n → Fin 16) :
    plan (digits c,r.val)=((index n (rootWord r c)).val,(state (c r)).1.val,(state (c r)).2.val) := by
  unfold plan; rw [address_correct]; simp only [digits,List.getD_ofFn_of_lt _ r.isLt]; rfl

end Color.FlatReadoutAddress
