import GluonHardness.CountingGlobalGraphCore

/-! Exact coloring decomposition of the literal shared-vertex graph.  Every
strip terminal is an existing wheel or chain vertex; only the explicitly
enumerated strip interior vertices are independently colored. -/
namespace CountingGlobalColorFiber
open CountingGlobalGraphCore
set_option maxHeartbeats 1000000

abbrev WheelColors (N : Nat) (α : Type) := Fin N → Fin 7 → α
abbrev ChainColors (M : Nat) (α : Type) := Fin M → Fin 14 → α
abbrev StripColors (M r : Nat) (α : Type) := (Fin M × Fin 2) →
  Fin (CountingColorMixerStripGraph.vertexCount (2*r-1)) → α
abbrev Pieces (N M r : Nat) (α : Type) :=
  WheelColors N α × ChainColors M α × StripColors M r α

def terminalColor (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3))
    (w : WheelColors N α) (c : ChainColors M α) (d : Fin M × Fin 2) : Fin 4 → α :=
  ![w (wheelPort ι d 0).1 (wheelPort ι d 0).2,
    w (wheelPort ι d 1).1 (wheelPort ι d 1).2,
    c (chainPort d 0).1 (chainPort d 0).2,
    c (chainPort d 1).1 (chainPort d 1).2]

def Compatible (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (p : Pieces N M r α) : Prop :=
  ∀d t,p.2.2 d ((CountingStripTerminals.stripEquiv r hr).symm (.inl t))=
    terminalColor ι p.1 p.2.1 d t

def restrict (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (z : Vertex N M r → α) : Pieces N M r α :=
  (fun v i=>z (.inl (v,i)),fun e i=>z (.inr (.inl (e,i))),
    fun d i=>z (stripLabel ι r hr d i))

theorem restrict_compatible (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3))
    (r : Nat) (hr : 0<r) (z : Vertex N M r → α) : Compatible ι r hr (restrict ι r hr z) := by
  intro d t
  simp only [restrict,stripLabel,Equiv.apply_symm_apply,Sum.elim_inl]
  fin_cases t <;> rfl

def join (r : Nat) (hr : 0<r) (p : Pieces N M r α) : Vertex N M r → α
  | .inl (v,i) => p.1 v i
  | .inr (.inl (e,i)) => p.2.1 e i
  | .inr (.inr (d,i)) => p.2.2 d ((CountingStripTerminals.stripEquiv r hr).symm (.inr i))

theorem join_terminal (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (p : Pieces N M r α) (d : Fin M × Fin 2) (t : Fin 4) :
    join r hr p (terminalLabel ι r d t)=terminalColor ι p.1 p.2.1 d t := by
  fin_cases t <;> rfl

theorem join_strip (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (p : Pieces N M r α) (hp : Compatible ι r hr p)
    (d : Fin M × Fin 2) (i : Fin (CountingColorMixerStripGraph.vertexCount (2*r-1))) :
    join r hr p (stripLabel ι r hr d i)=p.2.2 d i := by
  obtain ⟨v,hv⟩ := (CountingStripTerminals.stripEquiv r hr).symm.surjective i
  subst i
  rcases v with t|j
  · simp only [stripLabel,Equiv.apply_symm_apply,Sum.elim_inl,join_terminal]
    exact (hp d t).symm
  · simp only [stripLabel,Equiv.apply_symm_apply,Sum.elim_inr,join]

theorem join_restrict (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (z : Vertex N M r → α) : join r hr (restrict ι r hr z)=z := by
  funext v
  rcases v with ⟨v,i⟩|⟨e,i⟩|⟨d,i⟩
  · rfl
  · rfl
  · simp only [join,restrict,stripLabel,Equiv.apply_symm_apply,Sum.elim_inr]

theorem restrict_join (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (p : Pieces N M r α) (hp : Compatible ι r hr p) : restrict ι r hr (join r hr p)=p := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · funext d i
      exact join_strip ι r hr p hp d i

def colorsEquiv (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r) :
    (Vertex N M r → α) ≃ {p : Pieces N M r α // Compatible ι r hr p} where
  toFun z := ⟨restrict ι r hr z,restrict_compatible ι r hr z⟩
  invFun p := join r hr p.1
  left_inv := join_restrict ι r hr
  right_inv p := Subtype.ext (restrict_join ι r hr p.1 p.2)

def numberedColorsEquiv (N M r : Nat) (α : Type) :
    (Fin (vertexCount N M r) → α) ≃ (Vertex N M r → α) :=
  Equiv.arrowCongr (vertexEnumeration N M r).symm (Equiv.refl α)

end CountingGlobalColorFiber
