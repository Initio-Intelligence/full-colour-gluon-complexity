import GluonHardness.FlatReadoutAddress
namespace Color.FlatInputAddress
open Turing.MultiTapeTM PhysicalRadixAddress ColoredRankedConvolution
open BinaryScatteringPreparation PreparedPhysicalEvaluator InclusiveArrayAmplitude
open FourGluonSeed SeparableTreeVertices SourceCountingReduction RationalInterpolationRuntime
open ColoredArrayConvolution
set_option maxHeartbeats 1000000

abbrev Addr := ℕ×ℕ
abbrev addrEnc := encPair encUnary encNat
def flags (t : Addr) := (List.range t.1).map (fun i => decide (atDigit t.2 i≠0))
def occupied (t : Addr) := (List.range t.1).filter (fun i => atDigit t.2 i≠0)

theorem digit_nonzero {n} (x : Word 16 n) (i : Fin n) : atDigit (index n x).val i.val≠0 ↔ i∈support x := by
  rw [at_index]; cases h : x i <;> simp [support,h,digit]
theorem flags_correct {n} (x : Word 16 n) : flags (n,(index n x).val)=mask (support x) := by
  apply List.ext_getElem
  · simp [flags,mask]
  · intro i ha hb
    have hi : i<n := by simpa [flags] using ha
    simp only [flags,List.getElem_map,List.getElem_range,mask,List.getElem_ofFn]
    exact decide_eq_decide.mpr (digit_nonzero x ⟨i,hi⟩)

theorem flags_time : ComputableInPolyTime flags addrEnc maskEnc := by
  unfold flags; apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · have h := digit_time (show ComputableInPolyTime (fun x : Addr×ℕ => x.1.2) (encPair addrEnc encUnary) encNat by fun_prop)
      (show ComputableInPolyTime (fun x : Addr×ℕ => x.2) (encPair addrEnc encUnary) encUnary by fun_prop)
    exact ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.decide_ne h.tidy (.const 0))
theorem occupied_time : ComputableInPolyTime occupied addrEnc (encList encUnary) := by
  unfold occupied; apply ComputableInPolyTime.filterWithInput (encA:=encUnary)
  · fun_prop
  · have h := digit_time (show ComputableInPolyTime (fun x : Addr×ℕ => x.1.2) (encPair addrEnc encUnary) encNat by fun_prop)
      (show ComputableInPolyTime (fun x : Addr×ℕ => x.2) (encPair addrEnc encUnary) encUnary by fun_prop)
    exact ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.decide_ne h.tidy (.const 0))

def lookup (t : Addr) := (occupied t).getD 0 0
@[fun_prop] theorem lookup_time : ComputableInPolyTime lookup addrEnc encUnary := by
  apply ComputableInPolyTime.of_tidy
  exact (ComputableTidilyInPolyTime.listGetD (encA:=encUnary) 0).comp (occupied_time.tidy.prod (.const 0))

theorem lookup_correct {n} (x : Word 16 n) (hs : (support x).card=1) :
    lookup (n,(index n x).val)=((support x).min' (Finset.card_pos.mp (by omega))).val := by
  obtain ⟨s,he⟩ := Finset.card_eq_one.mp hs
  have hl : (occupied (n,(index n x).val)).length=1 := (rank_index x).trans hs
  obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp hl
  have hm : s.val∈occupied (n,(index n x).val) := List.mem_filter.mpr ⟨List.mem_range.mpr s.isLt,
    by simpa using (digit_nonzero x s).mpr (by simp [he])⟩
  have hmin := (support x).min'_mem (Finset.card_pos.mp (by omega : 0<(support x).card))
  have mem : ∀ j ∈ support x, j = s := by rw [he]; simp
  have hEq := mem _ hmin
  rw [hi,List.mem_singleton] at hm
  simp only [lookup,hi,List.getD_cons_zero,hEq,hm]

abbrev Args := Momenta×Addr
abbrev enc := encPair momsEnc addrEnc
def singleton (o : Component) (x : Args) :=
  let i := lookup x.2
  let v := atDigit x.2.2 i
  if (occupied x.2).length=1 then
    if v=o.1.val+1 then frameEntry x.1 i 0 o.2.val
    else if v=o.1.val+9 then frameEntry x.1 i 1 o.2.val else (0,1)
  else (0,1)

theorem singleton_correct {n} (p : Momenta) (x : Word 16 n) (o : Component) :
    singleton o (p,n,(index n x).val)=leaf p x o := by
  have hlen : (occupied (n,(index n x).val)).length=(support x).card := rank_index x
  by_cases hs : (support x).card=1
  · let i := (support x).min' (Finset.card_pos.mp (by omega))
    have hit := lookup_correct x hs
    change lookup _=i.val at hit
    rw [singleton,leaf,hlen,if_pos hs,dif_pos hs,hit,at_index]
    have hi := (support x).min'_mem (Finset.card_pos.mp (by omega : 0<(support x).card))
    change i∈support x at hi
    cases hx : x i with
    | none => simp [support,hx] at hi
    | some s =>
      have codes (s : Fin 16) (c : ColorIndex) :
          (digit (some s)=c.val+1 ↔ (state s).1=0 ∧ c=(state s).2) ∧
          (digit (some s)=c.val+9 ↔ (state s).1=1 ∧ c=(state s).2) := by decide +revert
      change (if digit (some s)=_ then _ else if digit (some s)=_ then _ else _)=
        (if o.1=(state ((x i).getD 0)).2 then frameEntry p i (state ((x i).getD 0)).1 o.2 else _)
      rw [hx]; simp only [Option.getD_some,(codes s o.1).1,(codes s o.1).2]
      by_cases c : o.1=(state s).2 <;> simp only [c,and_true,and_false,if_true,if_false]
      have hh : (state s).1=0 ∨ (state s).1=1 := by have := (state s).1.isLt; omega
      rcases hh with h|h <;> simp [h]
  · simp [singleton,leaf,hlen,hs]

theorem singleton_time (o : Component) : ComputableInPolyTime (singleton o) enc fractionEncoding := by
  have ai := ComputableInPolyTime.snd momsEnc addrEnc
  have hi := lookup_time.comp ai
  have ho := occupied_time.comp ai
  have hv := digit_time (show ComputableInPolyTime (fun t : Args => t.2.2) enc encNat by fun_prop) hi
  have hframe (a : ℕ) := frameEntry_polytime.comp (((ComputableInPolyTime.fst momsEnc addrEnc).prod hi).prod (.const a) |>.prod (.const o.2.val))
  have hz := ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.decide_eq' hv.tidy (ComputableTidilyInPolyTime.const (o.1.val+1)))
  have hz' := ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.decide_eq' hv.tidy (ComputableTidilyInPolyTime.const (o.1.val+9)))
  unfold singleton; dsimp only; fun_prop

end Color.FlatInputAddress
