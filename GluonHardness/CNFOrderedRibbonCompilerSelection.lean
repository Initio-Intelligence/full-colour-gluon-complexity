import GluonHardness.CNFOrderedRibbonCompilerKeys
import GluonHardness.CNFOrderedRibbonSubgraph

/-! Exact tagged-edge correspondence to the literal compiler. -/
noncomputable section
namespace SourceCountingReduction.CNFOrderedRibbonCompiler
open CNFOrderedRibbon EncodedCNFIndependent

def edgeKey {O : Nat} (θ : Equiv.Perm (Fin O)) (p : Fin O × Fin 4) : Nat × Nat :=
  if p.2=3 then (min p.1.val (θ p.1).val,max p.1.val (θ p.1).val+3)
  else (p.1.val,p.2.val)

theorem edgeKey_base {O : Nat} (θ : Equiv.Perm (Fin O)) (o : Fin O)
    (j : Fin 4) (hj : j≠3) : edgeKey θ (o,j)=(o.val,j.val) := by
  simp [edgeKey,hj]

theorem edgeKey_clause {O : Nat} (θ : Equiv.Perm (Fin O)) (o : Fin O) :
    edgeKey θ (o,3)=(min o.val (θ o).val,max o.val (θ o).val+3) := by simp [edgeKey]

theorem edgeKey_mem (os : List Occurrence) (θ : Equiv.Perm (Fin os.length))
    (hc : ∀ o p,θ.SameCycle o p ↔ (os.get o).1=(os.get p).1)
    (o : Fin os.length) (j : Fin 4) (hj : j≠3 ∨ keepClause θ o) :
    edgeKey θ (o,j)∈keys os := by
  by_cases h : j=3
  · subst j
    have hk := hj.resolve_left (not_not.mpr rfl)
    have he := (hc o (θ o)).mp (Equiv.Perm.SameCycle.refl θ o).apply_right
    rcases lt_or_gt_of_ne hk.1.symm with hlt|hlt
    · simpa only [edgeKey_clause,Nat.min_eq_left hlt.le,Nat.max_eq_right hlt.le] using
        key_clique_mem os o (θ o) hlt he
    · simpa only [edgeKey_clause,Nat.min_eq_right hlt.le,Nat.max_eq_left hlt.le] using
        key_clique_mem os (θ o) o hlt he.symm
  · rw [edgeKey_base θ o j h]
    exact key_base_mem os o ⟨j.val,by have := j.isLt; have : j.val≠3 := fun h'=>h (Fin.ext h'); omega⟩

theorem edgeKey_injective {O : Nat} (θ : Equiv.Perm (Fin O))
    (a b : Fin O × Fin 4) (ha : a.2≠3 ∨ keepClause θ a.1)
    (hb : b.2≠3 ∨ keepClause θ b.1) (he : edgeKey θ a=edgeKey θ b) : a=b := by
  rcases a with ⟨a,i⟩; rcases b with ⟨b,j⟩
  by_cases hi : i=3 <;> by_cases hj : j=3
  · subst i; subst j
    simp only [edgeKey_clause,Prod.mk.injEq] at he
    have ha' := ha.resolve_left (not_not.mpr rfl)
    have hb' := hb.resolve_left (not_not.mpr rfl)
    have ho : (a=b ∧ θ a=θ b) ∨ (a=θ b ∧ θ a=b) := by
      have h1 := he.1; have h2 := he.2
      have hh : (a.val=b.val ∧ (θ a).val=(θ b).val) ∨
          (a.val=(θ b).val ∧ (θ a).val=b.val) := by omega
      exact hh.elim (fun h=>Or.inl ⟨Fin.ext h.1,Fin.ext h.2⟩)
        (fun h=>Or.inr ⟨Fin.ext h.1,Fin.ext h.2⟩)
    exact Prod.ext (retained_edge_unique θ ha' hb' ho) rfl
  · subst i
    have hh := congrArg Prod.snd he
    rw [edgeKey_clause,edgeKey_base θ b j hj] at hh
    have := j.isLt
    have : j.val≠3 := fun h=>hj (Fin.ext h)
    simp only at hh
    omega
  · subst j
    have hh := congrArg Prod.snd he
    rw [edgeKey_base θ a i hi,edgeKey_clause] at hh
    have := i.isLt
    have : i.val≠3 := fun h=>hi (Fin.ext h)
    simp only at hh
    omega
  · rw [edgeKey_base θ a i hi,edgeKey_base θ b j hj] at he
    exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))

def selectedKey (os : List Occurrence) (θ : Equiv.Perm (Fin os.length))
    (hc : ∀ o p,θ.SameCycle o p ↔ (os.get o).1=(os.get p).1)
    (e : selectedEdges θ) : {k // k∈keys os} :=
  ⟨edgeKey θ (finProdFinEquiv.symm e.val),edgeKey_mem os θ hc _ _ (by
    have h := e.property
    rw [←Equiv.apply_symm_apply finProdFinEquiv e.val,mem_selectedEdges] at h
    exact h)⟩

theorem selectedKey_injective (os : List Occurrence) (θ : Equiv.Perm (Fin os.length))
    (hc : ∀ o p,θ.SameCycle o p ↔ (os.get o).1=(os.get p).1) :
    Function.Injective (selectedKey os θ hc) := by
  intro a b hab
  apply Subtype.ext
  apply finProdFinEquiv.symm.injective
  apply edgeKey_injective θ _ _
  · have h := a.property
    rw [←Equiv.apply_symm_apply finProdFinEquiv a.val,mem_selectedEdges] at h
    exact h
  · have h := b.property
    rw [←Equiv.apply_symm_apply finProdFinEquiv b.val,mem_selectedEdges] at h
    exact h
  · exact congrArg Subtype.val hab

theorem selectedKey_surjective (os : List Occurrence) (θ : Equiv.Perm (Fin os.length))
    (hc : ∀ o p,θ.SameCycle o p ↔ (os.get o).1=(os.get p).1)
    (hs : ∀ o,θ o=o ∨ θ (θ o)=o ∨ θ (θ (θ o))=o) :
    Function.Surjective (selectedKey os θ hc) := by
  rintro ⟨⟨o,j⟩,hk⟩
  obtain ⟨ho,hj⟩ := (mem_keys os (o,j)).mp hk
  rcases List.mem_append.mp hj with hj|hj
  · have hjlt : j<3 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hj; omega
    let a : Fin os.length := ⟨o,ho⟩
    let b : Fin 4 := ⟨j,by omega⟩
    have hb : b≠3 := by intro h; have := congrArg Fin.val h; dsimp [b] at this; omega
    refine ⟨⟨finProdFinEquiv (a,b),(mem_selectedEdges θ a b).mpr (Or.inl hb)⟩,?_⟩
    apply Subtype.ext
    change edgeKey θ (finProdFinEquiv.symm (finProdFinEquiv (a,b)))=(o,j)
    rw [Equiv.symm_apply_apply,edgeKey_base θ a b hb]
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
    simp only [List.mem_filter,List.mem_range,decide_eq_true_eq] at hp
    let a : Fin os.length := ⟨o,ho⟩
    let b : Fin os.length := ⟨p,hp.1⟩
    have hab : a<b := hp.2.1
    have he : (os.get a).1=(os.get b).1 := by
      simpa only [List.getD_eq_getElem _ _ ho,List.getD_eq_getElem _ _ hp.1,
        List.get_eq_getElem] using hp.2.2
    obtain ⟨q,hq,hqedge⟩ := cycle_retainedAdjacent θ (hs a) (ne_of_lt hab) ((hc a b).mpr he)
    refine ⟨⟨finProdFinEquiv (q,3),(mem_selectedEdges θ q 3).mpr (Or.inr hq)⟩,?_⟩
    apply Subtype.ext
    change edgeKey θ (finProdFinEquiv.symm (finProdFinEquiv (q,3)))=(o,p+3)
    rw [Equiv.symm_apply_apply,edgeKey_clause]
    rcases hqedge with ⟨rfl,hqb⟩|⟨rfl,hqa⟩
    · rw [hqb,Nat.min_eq_left hp.2.1.le,Nat.max_eq_right hp.2.1.le]
    · rw [hqa,Nat.min_eq_right hp.2.1.le,Nat.max_eq_left hp.2.1.le]

def selectedKeyEquiv (os : List Occurrence) (θ : Equiv.Perm (Fin os.length))
    (hc : ∀ o p,θ.SameCycle o p ↔ (os.get o).1=(os.get p).1)
    (hs : ∀ o,θ o=o ∨ θ (θ o)=o ∨ θ (θ (θ o))=o) :
    selectedEdges θ ≃ {k // k∈keys os} :=
  Equiv.ofBijective (selectedKey os θ hc)
    ⟨selectedKey_injective os θ hc,selectedKey_surjective os θ hc hs⟩

#print axioms selectedKeyEquiv
end SourceCountingReduction.CNFOrderedRibbonCompiler
