import GluonHardness.ChromaticExpansion
import GluonHardness.GraphRibbonPrimal

noncomputable section
namespace GraphColoringCleanup
open SubdivisionInterpolation ChromaticExpansion
variable {v e : ℕ} (g : EdgeList v e)

theorem loop_zero (i : Fin e) (hi : g.left i=g.right i) : properColoringCount g=0 := by
  apply Fintype.card_eq_zero_iff.mpr
  exact ⟨fun c => c.property i (congrArg c.val hi)⟩

/-- The same unordered endpoint pairs impose exactly the same coloring restrictions,
irrespective of their multiplicities. -/
def support (g : EdgeList v e) (a b : Fin v) : Prop :=
  ∃ i,(g.left i=a ∧ g.right i=b) ∨ (g.left i=b ∧ g.right i=a)

theorem proper_iff (c : VertexColors v) :
    IsProper g c ↔ ∀ a b,support g a b → c a≠c b := by
  constructor
  · intro h a b ⟨i,he⟩
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h i
    · exact (h i).symm
  · intro h i; exact h _ _ ⟨i,Or.inl ⟨rfl,rfl⟩⟩

theorem parallel {s : ℕ} (h : EdgeList v s) (hs : ∀ a b,support g a b ↔ support h a b) :
    properColoringCount g=properColoringCount h := by
  apply Fintype.card_congr (Equiv.subtypeEquivRight ?_)
  intro c; simp only [proper_iff,hs]

def addIsolated (k : ℕ) : EdgeList (v+k) e where
  left i := (g.left i).castAdd k
  right i := (g.right i).castAdd k

def isolateEquiv (k : ℕ) : ProperColorings (addIsolated g k) ≃ ProperColorings g × (Fin k → Fin 64) where
  toFun c := (⟨fun i => c.val (i.castAdd k),c.property⟩,fun i => c.val (Fin.natAdd v i))
  invFun c := ⟨Fin.addCases c.1.val c.2,fun j => by
    simpa [addIsolated] using c.1.property j⟩
  left_inv c := by
    apply Subtype.ext; funext i; induction i using Fin.addCases <;> simp
  right_inv c := by ext <;> simp

theorem isolates (k : ℕ) : properColoringCount (addIsolated g k)=properColoringCount g*64^k := by
  unfold properColoringCount
  rw [Fintype.card_congr (isolateEquiv g k),Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

abbrev Component := Components g Finset.univ
def key (a : Fin v) : Component g := Quot.mk _ a
theorem key_edge (j : Fin e) : key g (g.left j)=key g (g.right j) :=
  Quot.sound ⟨j,Finset.mem_univ _,rfl,rfl⟩

abbrev Fiber (s : Component g) := {a : Fin v // key g a=s}
def FiberProper (s : Component g) (c : Fiber g s → Fin 64) :=
  ∀ j (h : key g (g.left j)=s),c ⟨g.left j,h⟩≠c ⟨g.right j,(key_edge g j).symm.trans h⟩
abbrev FiberColorings (s : Component g) := {c : Fiber g s → Fin 64 // FiberProper g s c}
instance (s : Component g) : Fintype (FiberColorings g s) := Fintype.ofFinite _

theorem fiber_value (c : ∀ s,FiberColorings g s) (a : Fin v) {s} (h : key g a=s) :
    (c s).val ⟨a,h⟩=(c (key g a)).val ⟨a,rfl⟩ := by cases h; rfl

def componentEquiv : ProperColorings g ≃ (∀ s,FiberColorings g s) where
  toFun c s := ⟨fun a => c.val a.val,fun j _ => c.property j⟩
  invFun c := ⟨fun a => (c (key g a)).val ⟨a,rfl⟩,fun j => by
    have h := (c (key g (g.left j))).property j rfl
    rwa [fiber_value g c (g.right j) (key_edge g j).symm] at h⟩
  left_inv _ := rfl
  right_inv c := by
    funext s; apply Subtype.ext; funext a
    obtain ⟨a,rfl⟩ := a
    rfl

theorem components : properColoringCount g=∏ s : Component g,Fintype.card (FiberColorings g s) := by
  classical
  rw [properColoringCount,Fintype.card_congr (componentEquiv g),Fintype.card_pi]

end GraphColoringCleanup
