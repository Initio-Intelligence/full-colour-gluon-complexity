import GluonHardness.DecoratedDiagramDecoder
import GluonHardness.PhysicalAddressRuntime
import Complexity.Foundations.Data.Nat.Radix

namespace Color.DecoratedRadix
open FourGluonSeed SeparableTreeVertices DecoratedDiagramWord DecoratedDiagramDecoder InclusiveScalarMonomials
open Turing.MultiTapeTM

def base (n : ℕ) := (n+2)*32
def bit : Bool ≃ Fin 2 :=
  ⟨fun b => if b then 1 else 0,fun i => decide (i.val=1),by intro b; cases b <;> rfl,
    by intro i; fin_cases i <;> rfl⟩
def number (n : ℕ) : Letter n ≃ Fin (base n) :=
  (((Equiv.sumCongr (Equiv.refl (Fin n)) bit).trans finSumFinEquiv).prodCongr ScalarTermCounter.components).trans finProdFinEquiv

abbrev Box (n : ℕ) := Fin (2*n+1) × Fin ((base n)^(2*n))

def packed {n} (w : List (Letter n)) := (finFunctionFinEquiv (fun i : Fin w.length => number n w[i.val])).val

theorem packed_eq {n} (w : List (Letter n)) : packed w=Nat.ofDigits (base n) (w.map fun a => (number n a).val) := by
  unfold packed
  have he : w.map (fun a => (number n a).val)=List.ofFn (fun i : Fin w.length => (number n w[i.val]).val) := by
    have hw : (List.ofFn (fun i : Fin w.length => w[i.val]))=w := List.ofFn_getElem
    simpa only [List.map_ofFn,Function.comp_def] using (congrArg (List.map (fun a => (number n a).val)) hw).symm
  rw [he,Nat.ofDigits_ofFn_eq_sum,finFunctionFinEquiv_apply]

def code {n} (r : Fin n) (c : Fin n → ColorIndex) (j : Term r) : Box n :=
  let w := tokens r c j
  let d := finFunctionFinEquiv (fun i : Fin w.length => number n w[i.val])
  let hl := tokens_length r c j
  (⟨w.length,Nat.lt_succ_of_le hl⟩,⟨d.val,d.isLt.trans_le (Nat.pow_le_pow_right (by unfold base; omega) hl)⟩)

def unpack {n} (x : Box n) : Option (List (Letter n)) :=
  if h : x.2.val<(base n)^x.1.val then
    some (List.ofFn fun i : Fin x.1.val => (number n).symm (finFunctionFinEquiv.symm ⟨x.2.val,h⟩ i))
  else none

def decode {n} (r : Fin n) (c : Fin n → ColorIndex) (x : Box n) :=
  (unpack x).bind (extract r c)

theorem reads {n} (r : Fin n) (c : Fin n → ColorIndex) (j : Term r) :
    unpack (code r c j)=some (tokens r c j) := by
  unfold code unpack
  simp only [Fin.eta,dif_pos (Fin.isLt _),Equiv.symm_apply_apply,List.ofFn_getElem]

theorem complete {n} (r : Fin n) (c : Fin n → ColorIndex) (j : Term r) :
    decode r c (code r c j)=some j := by rw [decode,reads,Option.bind_some,extract_tokens]

theorem sound {n} (r : Fin n) (c : Fin n → ColorIndex) (x : Box n) (j : Term r)
    (h : decode r c x=some j) : code r c j=x := by
  unfold decode unpack at h
  split at h
  · rename_i hx
    simp only [Option.bind_some] at h
    have he := tokens_extract _ _ _ _ h
    apply Prod.ext
    · apply Fin.ext
      change (tokens r c j).length=x.1.val
      rw [he,List.length_ofFn]
    · apply Fin.ext
      change packed (tokens r c j)=x.2.val
      rw [packed_eq,he,List.map_ofFn,Nat.ofDigits_ofFn_eq_sum]
      simp only [Function.comp_apply,Equiv.apply_symm_apply]
      rw [←finFunctionFinEquiv_apply]
      exact congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply (⟨x.2.val,hx⟩ : Fin ((base n)^x.1.val)))
  · contradiction

theorem sum {n} (r : Fin n) (c : Fin n → ColorIndex) (f : Term r → ℤ) :
    (∑ x : Box n,(decode r c x).elim 0 f)=∑ j,f j := by
  classical
  have one (x : Box n) : (decode r c x).elim 0 f=∑ j,if x=code r c j then f j else 0 := by
    cases h : decode r c x with
    | none =>
      simp only [Option.elim_none]; symm; apply Finset.sum_eq_zero
      intro j _; exact if_neg (fun h' => by rw [h',complete] at h; contradiction)
    | some j =>
      simp only [Option.elim_some]; rw [Finset.sum_eq_single j]
      · simp [sound r c x j h]
      · intro k _ hkj
        exact if_neg (fun he => hkj (Option.some.inj ((he ▸ complete r c k).symm.trans h)))
      · simp
  simp_rw [one]; rw [Finset.sum_comm]; simp

/-- The native digit reader takes a binary radix and address and a unary word length. -/
def digits (x : (ℕ×ℕ)×ℕ) := (List.range x.2).map (fun i => x.1.2/x.1.1^i%x.1.1)

abbrev inputEnc := encPair (encPair encNat encNat) encUnary
theorem digits_time : ComputableInPolyTime digits inputEnc (encList encNat) := by
  unfold digits
  apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · apply ComputableInPolyTime.of_tidy
    have ha : ComputableTidilyInPolyTime (fun z : ((ℕ×ℕ)×ℕ)×ℕ => z.1.1.1) (encPair inputEnc encUnary) encNat := by fun_prop
    have hv : ComputableTidilyInPolyTime (fun z : ((ℕ×ℕ)×ℕ)×ℕ => z.1.1.2) (encPair inputEnc encUnary) encNat := by fun_prop
    have hi : ComputableTidilyInPolyTime (fun z : ((ℕ×ℕ)×ℕ)×ℕ => z.2) (encPair inputEnc encUnary) encUnary := by fun_prop
    have hp := ComputableTidilyInPolyTime.binary_pow.comp (ha.prod hi)
    fun_prop

theorem unpack_digits {n} (x : Box n) (w : List (Letter n)) (h : unpack x=some w) :
    digits ((base n,x.2.val),x.1.val)=w.map (fun a => (number n a).val) := by
  unfold unpack at h; split at h
  · cases h
    apply List.ext_getElem
    · simp [digits]
    · intro i hi hj
      simp only [digits,List.getElem_map,List.getElem_range,List.getElem_ofFn,Equiv.apply_symm_apply]
      simp only [finFunctionFinEquiv_symm_apply_val]
  · contradiction

end Color.DecoratedRadix
