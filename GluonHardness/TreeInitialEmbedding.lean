import GluonHardness.TreeRootIndependence

/-! Initial label inclusions preserve the literal canonical tree sum. -/
noncomputable section
namespace Color.TreeInitialEmbedding
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeRootIndependence

def initialEmbedding (n m : ℕ) : Fin n ↪ Fin (n+m) :=
  ⟨Fin.castAdd m,fun _ _ h => Fin.ext (congrArg (fun x : Fin (n+m) => x.val) h)⟩

def liftTree {n : ℕ} (m : ℕ) : Tree n → Tree (n+m)
  | .leaf i => .leaf (Fin.castAdd m i)
  | .cubic T U => .cubic (liftTree m T) (liftTree m U)
  | .quartic T U V => .quartic (liftTree m T) (liftTree m U) (liftTree m V)

theorem liftTree_leaves {n : ℕ} (m : ℕ) (T : Tree n) :
    (liftTree m T).leaves=T.leaves.map (Fin.castAdd m) := by
  induction T <;> simp_all [liftTree,Tree.leaves]

theorem liftTree_minimum {n : ℕ} (m : ℕ) (T : Tree n) : (liftTree m T).minimum=T.minimum := by
  induction T <;> simp_all [liftTree,Tree.minimum]

theorem liftTree_canonical {n : ℕ} (m : ℕ) (T : Tree n) :
    (liftTree m T).Canonical ↔ T.Canonical := by
  induction T <;> simp_all [liftTree,Tree.Canonical,liftTree_minimum]

theorem liftTree_injective {n : ℕ} (m : ℕ) : Function.Injective (liftTree (n:=n) m) := by
  intro T
  induction T with
  | leaf i =>
    intro U h
    cases U with
    | leaf j => exact congrArg Tree.leaf ((initialEmbedding n m).injective (Tree.leaf.inj h))
    | cubic _ _ => cases h
    | quartic _ _ _ => cases h
  | cubic T U hT hU =>
    intro V h
    cases V with
    | leaf _ => cases h
    | cubic V W =>
      have hh := Tree.cubic.inj h
      exact congrArg₂ Tree.cubic (hT hh.1) (hU hh.2)
    | quartic _ _ _ => cases h
  | quartic T U V hT hU hV =>
    intro W h
    cases W with
    | leaf _ => cases h
    | cubic _ _ => cases h
    | quartic A B C =>
      have hh := Tree.quartic.inj h
      rw [hT hh.1,hU hh.2.1,hV hh.2.2]

theorem liftTree_leafset {n : ℕ} (m : ℕ) (T : Tree n) :
    (liftTree m T).leaves.toFinset=T.leaves.toFinset.map (initialEmbedding n m) := by
  ext i
  simp [liftTree_leaves,initialEmbedding]
  rfl

theorem liftTree_diagrams {n : ℕ} (m : ℕ) (S : Finset (Fin n)) (T : Tree n) :
    liftTree m T ∈ diagrams (S.map (initialEmbedding n m)) ↔ T ∈ diagrams S := by
  rw [mem_diagrams,mem_diagrams,liftTree_canonical,liftTree_leafset,liftTree_leaves]
  rw [List.nodup_map_iff (show Function.Injective (Fin.castAdd m : Fin n → Fin (n+m)) from
    (initialEmbedding n m).injective)]
  simp

theorem liftTree_momentum {n : ℕ} (m : ℕ) (p : Fin (n+m) → R4) (T : Tree n) :
    (liftTree m T).momentum p=T.momentum (p ∘ Fin.castAdd m) := by
  induction T <;> simp_all [liftTree,Tree.momentum,Function.comp_apply]

theorem liftTree_current {n : ℕ} (m : ℕ) (p ε : Fin (n+m) → R4)
    (c : Fin (n+m) → ColorIndex) (T : Tree n) :
    (liftTree m T).current p ε c=T.current (p ∘ Fin.castAdd m) (ε ∘ Fin.castAdd m) (c ∘ Fin.castAdd m) := by
  induction T <;> simp_all [liftTree,Tree.current,liftTree_momentum,Function.comp_apply]

theorem liftTree_amputated {n : ℕ} (m : ℕ) (p ε : Fin (n+m) → R4)
    (c : Fin (n+m) → ColorIndex) (T : Tree n) :
    (liftTree m T).amputated p ε c=T.amputated (p ∘ Fin.castAdd m) (ε ∘ Fin.castAdd m) (c ∘ Fin.castAdd m) := by
  cases T <;> simp [liftTree,Tree.amputated,liftTree_momentum,liftTree_current,Function.comp_apply]

theorem liftTree_surjective_of_leaves {n : ℕ} (m : ℕ) (T : Tree (n+m))
    (h : ∀ i ∈ T.leaves, ∃ a : Fin n, Fin.castAdd m a=i) : ∃ U : Tree n, liftTree m U=T := by
  induction T with
  | leaf i =>
    obtain ⟨a,ha⟩ := h i (by simp [Tree.leaves])
    exact ⟨.leaf a,congrArg Tree.leaf ha⟩
  | cubic T U hT hU =>
    obtain ⟨A,hA⟩ := hT (fun i hi => h i (by simp only [Tree.leaves,List.mem_append]; exact Or.inl hi))
    obtain ⟨B,hB⟩ := hU (fun i hi => h i (by simp only [Tree.leaves,List.mem_append]; exact Or.inr hi))
    exact ⟨.cubic A B,congrArg₂ Tree.cubic hA hB⟩
  | quartic T U V hT hU hV =>
    obtain ⟨A,hA⟩ := hT (fun i hi => h i (by simp only [Tree.leaves,List.mem_append]; exact Or.inl (Or.inl hi)))
    obtain ⟨B,hB⟩ := hU (fun i hi => h i (by simp only [Tree.leaves,List.mem_append]; exact Or.inl (Or.inr hi)))
    obtain ⟨C,hC⟩ := hV (fun i hi => h i (by simp only [Tree.leaves,List.mem_append]; exact Or.inr hi))
    refine ⟨.quartic A B C,?_⟩
    simp only [liftTree,hA,hB,hC]

theorem liftTree_diagram_surjective {n : ℕ} (m : ℕ) (S : Finset (Fin n)) (T : Tree (n+m))
    (hT : T ∈ diagrams (S.map (initialEmbedding n m))) :
    ∃ U ∈ diagrams S, liftTree m U=T := by
  have hs := ((mem_diagrams _ _).mp hT).2.2
  have hl : ∀ i ∈ T.leaves, ∃ a : Fin n, Fin.castAdd m a=i := by
    intro i hi
    have hm : i ∈ S.map (initialEmbedding n m) := hs ▸ List.mem_toFinset.mpr hi
    obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hm
    exact ⟨a,ha⟩
  obtain ⟨U,hU⟩ := liftTree_surjective_of_leaves m T hl
  refine ⟨U,?_,hU⟩
  apply (liftTree_diagrams m S U).mp
  rwa [hU]

theorem amputatedCurrent_initial {n : ℕ} (m : ℕ) (p ε : Fin (n+m) → R4)
    (c : Fin (n+m) → ColorIndex) (S : Finset (Fin n)) :
    amputatedCurrent p ε c (S.map (initialEmbedding n m)) =
      amputatedCurrent (p ∘ Fin.castAdd m) (ε ∘ Fin.castAdd m) (c ∘ Fin.castAdd m) S := by
  unfold amputatedCurrent
  symm
  apply Finset.sum_bij (fun T _ => liftTree m T)
  · intro T hT
    exact (liftTree_diagrams m S T).mpr hT
  · intro T _ U _ he
    exact liftTree_injective m he
  · intro T hT
    obtain ⟨U,hU,he⟩ := liftTree_diagram_surjective m S T hT
    exact ⟨U,hU,he⟩
  · intro T _
    exact (liftTree_amputated m p ε c T).symm

theorem supportedAmplitude_initial {n : ℕ} (m : ℕ) (p ε : Fin (n+m) → R4)
    (c : Fin (n+m) → ColorIndex) (S : Finset (Fin n)) (r : Fin n) :
    supportedAmplitude p ε c (S.map (initialEmbedding n m)) (Fin.castAdd m r) =
      supportedAmplitude (p ∘ Fin.castAdd m) (ε ∘ Fin.castAdd m) (c ∘ Fin.castAdd m) S r := by
  have he : (S.map (initialEmbedding n m)).erase (Fin.castAdd m r)=
      (S.erase r).map (initialEmbedding n m) := (Finset.map_erase _ _ _).symm
  simp only [supportedAmplitude,Finset.card_map,he,amputatedCurrent_initial,Function.comp_apply]

theorem supportedAmplitude_univ_initial {n : ℕ} (m : ℕ) (p ε : Fin (n+m) → R4)
    (c : Fin (n+m) → ColorIndex) (r : Fin n) :
    supportedAmplitude p ε c (Finset.univ.map (initialEmbedding n m)) (Fin.castAdd m r) =
      amplitude (p ∘ Fin.castAdd m) (ε ∘ Fin.castAdd m) (c ∘ Fin.castAdd m) r := by
  rw [supportedAmplitude_initial]
  simp only [supportedAmplitude,Finset.card_univ,Fintype.card_fin,amplitude]

theorem supported_seed_amplitude (m : ℕ) (p ε : Fin (4+m) → R4)
    (c : Fin (4+m) → ColorIndex) (hp : p ∘ Fin.castAdd m=momentum) :
    supportedAmplitude p ε c (Finset.univ.map (initialEmbedding 4 m)) (Fin.castAdd m 0) =
      feynmanAmplitude (ε ∘ Fin.castAdd m) (c ∘ Fin.castAdd m) := by
  rw [supportedAmplitude_univ_initial,hp,amplitude_four_eq]

#print axioms amputatedCurrent_initial
#print axioms supportedAmplitude_initial
#print axioms supportedAmplitude_univ_initial
#print axioms supported_seed_amplitude
#print axioms liftTree_diagrams
end Color.TreeInitialEmbedding
