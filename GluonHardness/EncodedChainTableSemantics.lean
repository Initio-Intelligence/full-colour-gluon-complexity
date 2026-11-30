import GluonHardness.EncodedChainTable
import GluonHardness.EncodedGadgetTableSemantics
noncomputable section
namespace Color.EncodedChainTableSemantics
open ChainGadget EncodedGadgetTableSemantics

theorem internal_endpoint {m e : ℕ} (W : ClosedFourWiring m e) (n : ℕ)
    (i : Fin m) (j : Fin n) (leg s : Fin 2) :
    (chainWiring W n).symm (chainEdgeEquiv n (Sum.inl (i,(j,leg))),s) =
      (finProdFinEquiv (i,(chainPortInv n (Sum.inl ((j,leg),s))).1),
       (chainPortInv n (Sum.inl ((j,leg),s))).2) := by
  unfold chainWiring
  simp only [Equiv.symm_trans_apply,Equiv.symm_apply_apply,
    Equiv.prodCongr_symm,Equiv.prodCongr_apply,Equiv.refl_symm,Equiv.refl_apply,
    Equiv.symm_symm,Prod.map_apply]
  rfl

theorem external_endpoint {m e : ℕ} (W : ClosedFourWiring m e) (n : ℕ)
    (edge : Fin e) (s : Fin 2) :
    (chainWiring W n).symm (chainEdgeEquiv n (Sum.inr edge),s) =
      (finProdFinEquiv ((W.symm (edge,s)).1,
        (chainPortInv n (Sum.inr (W.symm (edge,s)).2)).1),
       (chainPortInv n (Sum.inr (W.symm (edge,s)).2)).2) := by
  unfold chainWiring
  simp only [Equiv.symm_trans_apply,Equiv.symm_apply_apply,
    Equiv.prodCongr_symm,Equiv.prodCongr_apply,Equiv.refl_symm,Equiv.refl_apply,
    Equiv.symm_symm,Prod.map_apply]
  rfl

theorem chainRecord_eq {m e : ℕ} (W : ClosedFourWiring m e) (n : ℕ)
    (edge : Fin (m*(n*2)+e)) :
    EncodedChainTable.chainRecord m n (wireTable W) edge.val =
      ((((chainWiring W n).symm (edge,0)).1.val,((chainWiring W n).symm (edge,0)).2.val),
       (((chainWiring W n).symm (edge,1)).1.val,((chainWiring W n).symm (edge,1)).2.val)) := by
  obtain ⟨x,rfl⟩ := (chainEdgeEquiv n).surjective edge
  cases x with
  | inl x =>
    rcases x with ⟨i,j,leg⟩
    have hi := i.isLt
    have hj := j.isLt
    have hl := leg.isLt
    have hn : 0<n*2 := by omega
    have hv : (chainEdgeEquiv n (Sum.inl (i,(j,leg))) : Fin (m*(n*2)+e)).val =
        (leg.val+2*j.val)+(n*2)*i.val := rfl
    have hlocal : leg.val+2*j.val<n*2 := by omega
    have hlt : (leg.val+2*j.val)+(n*2)*i.val<m*(n*2) := by
      calc
        _ < n*2+(n*2)*i.val := Nat.add_lt_add_right hlocal _
        _ = (i.val+1)*(n*2) := by ring
        _ ≤ m*(n*2) := Nat.mul_le_mul_right _ hi
    rw [internal_endpoint,internal_endpoint]
    simp only [EncodedChainTable.chainRecord,hv,hlt,if_pos]
    have hd : ((leg.val+2*j.val)+(n*2)*i.val)/(n*2)=i.val := by
      rw [Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt hlocal,Nat.zero_add]
    have hm : ((leg.val+2*j.val)+(n*2)*i.val)%(n*2)=leg.val+2*j.val := by
      simp [Nat.add_mod,Nat.mod_eq_of_lt hlocal]
    rw [hd,hm]
    have hd2 : (leg.val+2*j.val)/2=j.val := by omega
    have hm2 : (leg.val+2*j.val)%2=leg.val := by omega
    rw [hd2,hm2]
    simp [chainPortInv,finProdFinEquiv,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  | inr edge =>
    have hv : (chainEdgeEquiv n (Sum.inr edge) : Fin (m*(n*2)+e)).val = m*(n*2)+edge.val := rfl
    rw [external_endpoint,external_endpoint]
    simp only [EncodedChainTable.chainRecord,hv,Nat.not_lt_of_ge (Nat.le_add_right _ _),
      if_false,Nat.add_sub_cancel_left,wireTable,List.getElem?_ofFn,dif_pos edge.isLt,
      Option.getD_some]
    generalize W.symm (edge,0) = a
    generalize W.symm (edge,1) = b
    rcases a with ⟨ai,ap⟩
    rcases b with ⟨bi,bp⟩
    fin_cases ap <;> fin_cases bp <;>
      simp [EncodedChainTable.boundaryPort,chainPortInv,finProdFinEquiv,Nat.add_comm]

theorem chain_eq_wireTable {m e : ℕ} (W : ClosedFourWiring m e) (n : ℕ) :
    EncodedChainTable.chain m n (wireTable W) = wireTable (chainWiring W n) := by
  have hw : (wireTable W).length=e := by simp [wireTable]
  unfold EncodedChainTable.chain
  rw [hw, ←map_finRange_val, List.map_map]
  conv_rhs => rw [wireTable,List.ofFn_eq_map]
  apply List.map_congr_left
  intro edge _
  exact chainRecord_eq W n edge

theorem compile_eq_queryWord {m e : ℕ} (W : ClosedFourWiring m e) (n : ℕ) :
    EncodedChainTable.compile m n (wireTable W) =
      EncodedColoredWordSemantics.encodeWord (EncodedColoredWordSemantics.queryWord W n) := by
  unfold EncodedChainTable.compile
  rw [chain_eq_wireTable,compile_eq_word]
  rfl

theorem compile_length {m e : ℕ} (W : ClosedFourWiring m e) (n : ℕ) :
    (EncodedChainTable.compile m n (wireTable W)).length =
      (m*(n+1))*7+(m*(n*2)+e) := by
  unfold EncodedChainTable.compile
  rw [chain_eq_wireTable,EncodedGadgetTableSemantics.compile_length]

#print axioms internal_endpoint
#print axioms external_endpoint
#print axioms chainRecord_eq
#print axioms chain_eq_wireTable
#print axioms compile_eq_queryWord
#print axioms compile_length
end Color.EncodedChainTableSemantics
