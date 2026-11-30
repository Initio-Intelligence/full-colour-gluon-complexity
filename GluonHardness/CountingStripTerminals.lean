import GluonHardness.CountingColorMixerStripGraph

/-! Computable deletion and reinsertion of the four distinct terminals of an
even-power strip. Interior vertices have explicit ascending numeric order. -/
namespace CountingStripTerminals
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

def terminal (r : Nat) (hr : 0<r) (i : Fin 4) : Fin (12*r+2) :=
  ⟨![0,1,12*r-1,12*r-4] i,by fin_cases i <;> simp <;> omega⟩

def interior (r : Nat) (hr : 0<r) (i : Fin (12*r-2)) : Fin (12*r+2) :=
  ⟨if i.val<12*r-6 then i.val+2 else if i.val<12*r-4 then i.val+3 else i.val+4,by
    have hi := i.isLt
    split_ifs <;> omega⟩

def split (r : Nat) (hr : 0<r) (v : Fin (12*r+2)) : Fin 4 ⊕ Fin (12*r-2) :=
  if v.val=0 then .inl 0 else if v.val=1 then .inl 1 else
  if v.val=12*r-1 then .inl 2 else if v.val=12*r-4 then .inl 3 else
  .inr ⟨if v.val<12*r-4 then v.val-2 else if v.val<12*r-1 then v.val-3 else v.val-4,by
    have hv := v.isLt
    split_ifs <;> omega⟩

def join (r : Nat) (hr : 0<r) : Fin 4 ⊕ Fin (12*r-2) → Fin (12*r+2) :=
  Sum.elim (terminal r hr) (interior r hr)

theorem join_split (r : Nat) (hr : 0<r) (v : Fin (12*r+2)) : join r hr (split r hr v)=v := by
  unfold split
  split_ifs with h0 h1 ha hb
  · apply Fin.ext; simpa [join,terminal] using h0.symm
  · apply Fin.ext; simpa [join,terminal] using h1.symm
  · apply Fin.ext; simpa [join,terminal] using ha.symm
  · apply Fin.ext; simpa [join,terminal] using hb.symm
  all_goals
    apply Fin.ext
    simp only [join,Sum.elim_inr,interior]
    have hv := v.isLt
    split_ifs <;> omega

theorem split_join (r : Nat) (hr : 0<r) (v : Fin 4 ⊕ Fin (12*r-2)) : split r hr (join r hr v)=v := by
  rcases v with v|v
  · fin_cases v <;> dsimp [join,terminal,split]
    all_goals (try split_ifs) <;> first | rfl | omega
  · have hv := v.isLt
    have hgood : 2≤(interior r hr v).val ∧ (interior r hr v).val≠12*r-1 ∧
        (interior r hr v).val≠12*r-4 := by
      unfold interior
      split_ifs <;> simp only <;> omega
    change split r hr (interior r hr v)=Sum.inr v
    simp only [split,if_neg (by omega : (interior r hr v).val≠0),
      if_neg (by omega : (interior r hr v).val≠1),if_neg hgood.2.1,if_neg hgood.2.2]
    apply congrArg Sum.inr
    apply Fin.ext
    simp only [interior]
    split_ifs <;> omega

def equivalence (r : Nat) (hr : 0<r) : Fin (12*r+2) ≃ Fin 4 ⊕ Fin (12*r-2) where
  toFun := split r hr
  invFun := join r hr
  left_inv := join_split r hr
  right_inv := split_join r hr

theorem strip_size (r : Nat) (hr : 0<r) : CountingColorMixerStripGraph.vertexCount (2*r-1)=12*r+2 := by
  rw [CountingColorMixerStripGraph.vertexCount_eq]
  omega

def stripEquiv (r : Nat) (hr : 0<r) :
    Fin (CountingColorMixerStripGraph.vertexCount (2*r-1)) ≃ Fin 4 ⊕ Fin (12*r-2) :=
  (finCongr (strip_size r hr)).trans (equivalence r hr)

#print axioms equivalence
#print axioms stripEquiv
end CountingStripTerminals
