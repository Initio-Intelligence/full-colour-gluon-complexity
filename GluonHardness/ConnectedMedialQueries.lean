import GluonHardness.BipartiteMedialQueries

noncomputable section
namespace Color.ConnectedMedialQueries
open ChainGadget MedialNetwork VariableSubdivision SubdivisionInterpolation
open ThreeLayerTrace

/-- Reachability in the undirected multigraph specified by its two endpoint functions. -/
def Joined {V E : Type} (l r : E → V) (a b : V) :=
  Relation.EqvGen (fun u v => ∃ e,l e=u ∧ r e=v) a b

def Connected {V E : Type} (l r : E → V) := ∀ a b,Joined l r a b

theorem connected_iff {V E : Type} (l r : E → V) :
    Connected l r ↔ ∀ f : V → Bool,(∀ j,f (l j)=f (r j)) → ∀ a b,f a=f b := by
  classical
  constructor
  · intro h f hf a b
    have hab := h a b
    induction hab with
    | rel _ _ he => obtain ⟨j,rfl,rfl⟩ := he; exact hf j
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih hj => exact ih.trans hj
  · intro h a b
    let f := fun v => decide (Joined l r a v)
    have hc (j) : f (l j)=f (r j) := by
      apply Bool.eq_iff_iff.mpr
      simp only [f,decide_eq_true_eq]
      have edge : Joined l r (l j) (r j) := .rel _ _ ⟨j,rfl,rfl⟩
      exact ⟨fun u => .trans _ _ _ u edge,fun u => .trans _ _ _ u (.symm _ _ edge)⟩
    have hh := h f hc a b
    have ha : f a=true := decide_eq_true (Relation.EqvGen.refl a : Joined l r a a)
    exact of_decide_eq_true (hh ▸ ha : f b=true)

def wiring {m e} (W : ClosedFourWiring m e) :=
  Connected (fun j => (W.symm (j,0)).1) (fun j => (W.symm (j,1)).1)

def cubic {v e} (G : ClosedColorGraph.CubicGraph v e) :=
  Connected (fun j => (G.incidence.symm (j,0)).1) (fun j => (G.incidence.symm (j,1)).1)

theorem chain {m e} (W : ClosedFourWiring m e) (hw : wiring W) (n : ℕ) : wiring (chainWiring W n) := by
  apply (connected_iff _ _).mpr
  intro f hf
  let t (i : Fin m) (j : Fin (n+1)) := f (finProdFinEquiv (i,j))
  have hstep (i : Fin m) (j : Fin n) : t i j.castSucc=t i j.succ := by
    have h := hf (chainEdgeEquiv n (Sum.inl (i,(j,0))))
    simp only [EncodedChainTableSemantics.internal_endpoint] at h
    exact h
  have hsite (i : Fin m) (j : Fin (n+1)) : t i j=t i 0 := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => exact (hstep i j).symm.trans ih
  have hg (j : Fin e) : t (W.symm (j,0)).1 0=t (W.symm (j,1)).1 0 := by
    have h := hf (chainEdgeEquiv n (Sum.inr j))
    simp only [EncodedChainTableSemantics.external_endpoint] at h
    exact (hsite _ _).symm.trans (h.trans (hsite _ _))
  intro a b
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨k,s⟩,rfl⟩ := finProdFinEquiv.surjective b
  exact (hsite i j).trans (((connected_iff _ _).mp hw (fun i => t i 0) hg i k).trans (hsite k s).symm)

theorem ladder (f : Fin 6 → Bool) (hf : ∀ j : Fin 7,
    f (ladderPortInv (Sum.inl (j,0))).1=f (ladderPortInv (Sum.inl (j,1))).1) : ∀ a,f a=f 0 := by
  have h0 := hf 0; have h1 := hf 1; have h2 := hf 2; have h3 := hf 3
  have h4 := hf 4; have h5 := hf 5; have h6 := hf 6
  simp [ladderPortInv] at h0 h1 h2 h3 h4 h5 h6
  intro a; fin_cases a <;> grind

theorem expanded {m e} (W : ClosedFourWiring m e) (hw : wiring W) : cubic (expandedCubicGraph W) := by
  apply (connected_iff _ _).mpr
  intro f hf
  let t (i : Fin m) (j : Fin 6) := f (finProdFinEquiv (i,j))
  have hsite (i : Fin m) := ladder (t i) (fun j => by
    have h := hf (expandedEdgeEquiv (Sum.inl (i,j)))
    simpa only [EncodedGadgetTableSemantics.internal_endpoint] using h)
  have hg (j : Fin e) : t (W.symm (j,0)).1 0=t (W.symm (j,1)).1 0 := by
    have h := hf (expandedEdgeEquiv (Sum.inr j))
    simp only [EncodedGadgetTableSemantics.external_endpoint] at h
    exact (hsite _ _).symm.trans (h.trans (hsite _ _))
  intro a b
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨k,s⟩,rfl⟩ := finProdFinEquiv.surjective b
  exact (hsite i j).trans (((connected_iff _ _).mp hw (fun i => t i 0) hg i k).trans (hsite k s).symm)

theorem medial {v e} {g : EdgeList v e} (R : GraphRibbon g) (hg : Connected g.left g.right) :
    wiring (medialWiring R.rotation) := by
  classical
  apply (connected_iff _ _).mpr
  intro f hf
  have hs (d : Dart e) : f d.1=f (R.rotation d).1 := by
    have h := hf (finProdFinEquiv d)
    simpa [EncodedMedialTableSemantics.medial_endpoint,portSplit] using h
  have he {a b : Dart e} (h : R.label a=R.label b) : f a.1=f b.1 := by
    obtain ⟨n,rfl⟩ := ((R.sameCycle a b).mpr h).exists_nat_pow_eq
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,←hs,ih]
  let L (v : Fin v) := f (R.surjective v).choose.1
  have hd (d : Dart e) : L (R.label d)=f d.1 := he (R.surjective (R.label d)).choose_spec
  have hL (i : Fin e) : L (g.left i)=L (g.right i) := by
    rw [←R.left i,←R.right i,hd,hd]
  intro i j
  exact (hd (i,0)).symm.trans (((connected_iff _ _).mp hg L hL _ _).trans (hd (j,0)))

theorem query {v e} {g : EdgeList v e} (R : GraphRibbon g) (hg : Connected g.left g.right) (i : ℕ) :
    cubic (EdgeColoredGadget.colorOrderedQueryGraph (medialWiring R.rotation) i) := by
  have h := expanded _ (chain _ (medial R hg) i)
  apply (connected_iff _ _).mpr
  intro f hf
  exact (connected_iff _ _).mp h f (fun j => hf j)

theorem subdivision {v e} (g : EdgeList v e) (hg : Connected g.left g.right) (n : Fin e → ℕ) :
    let G := EncodedSubdivisionEnumeration.explicitGraph g n
    Connected G.left G.right := by
  dsimp only
  apply (connected_iff _ _).mpr
  intro f hf
  let F (a : Vertices v n) := f (EncodedSubdivisionEnumeration.vertexEquiv n a)
  have path (i : Fin e) (j : Fin (n i+2)) : F (position g n i j)=F (.inl (g.left i)) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have h := hf (EncodedSubdivisionEnumeration.edgeEquiv n ⟨i,j⟩)
      simp only [EncodedSubdivisionEnumeration.explicitGraph,Equiv.symm_apply_apply] at h
      exact h.symm.trans ih
  have old (a b : Fin v) : F (.inl a)=F (.inl b) := by
    apply (connected_iff _ _).mp hg (fun x => F (.inl x)) _ a b
    intro i; simpa only [position_last] using (path i (Fin.last (n i+1))).symm
  have root (a : Vertices v n) : ∃ i : Fin v,F a=F (.inl i) := by
    rcases a with i | ⟨j,k⟩
    · exact ⟨i,rfl⟩
    · exact ⟨g.left j,by simpa only [position_internal] using path j k.castSucc.succ⟩
  intro a b
  obtain ⟨a,rfl⟩ := (EncodedSubdivisionEnumeration.vertexEquiv n).surjective a
  obtain ⟨b,rfl⟩ := (EncodedSubdivisionEnumeration.vertexEquiv n).surjective b
  obtain ⟨i,hi⟩ := root a
  obtain ⟨j,hj⟩ := root b
  exact hi.trans ((old i j).trans hj.symm)

end Color.ConnectedMedialQueries
