import GluonHardness.HamiltonianSpanningPermutation
import GluonHardness.HamiltonianLineContraction
import Mathlib.Tactic.DeriveFintype

/-! Munaro's hexagon implant at a vertex with three ports. A joint is named
by the opposite port on the outer six-cycle. The hub is adjacent to all joints. -/
namespace MunaroHexagon
open SimpleGraph Finset Equiv
inductive Site
  | port (i : Fin 3)
  | joint (i : Fin 3)
  | hub
  deriving DecidableEq,Fintype

def internal : Site → Site → Prop
  | .port i,.joint j | .joint j,.port i => i≠j
  | .joint _,.hub | .hub,.joint _ => True
  | _,_ => False

theorem internal_symm (a b : Site) : internal a b → internal b a := by
  cases a <;> cases b <;> simp [internal]

instance : DecidableRel internal := by
  intro a b; cases a <;> cases b <;> unfold internal <;> infer_instance

def third (a b : Fin 3) : Fin 3 := if a≠0 ∧ b≠0 then 0 else if a≠1 ∧ b≠1 then 1 else 2

def path (a b : Fin 3) : Fin 7 → Site :=
  ![.port a,.joint b,.port (third a b),.joint a,.hub,.joint (third a b),.port b]

theorem path_bijective (a b : Fin 3) (h : a≠b) : Function.Bijective (path a b) := by
  revert a b
  decide +revert

theorem path_edges (a b : Fin 3) (h : a≠b) (k : Fin 7) (hk : k.val+1<7) :
    internal (path a b k) (path a b ⟨k.val+1,hk⟩) := by
  revert a b k; decide +revert

@[simp] theorem path_first (a b : Fin 3) : path a b 0=.port a := rfl
@[simp] theorem path_last (a b : Fin 3) : path a b 6=.port b := rfl

variable {V : Type*} [Fintype V] [DecidableEq V]
structure Cubic (G : SimpleGraph V) where
  port : (v : V) → Fin 3 ≃ {w // G.Adj v w}

namespace Cubic
variable {G : SimpleGraph V} (c : Cubic G)
def neighbor (v : V) (i : Fin 3) : V := (c.port v i).val
def label {v w : V} (h : G.Adj v w) : Fin 3 := (c.port v).symm ⟨w,h⟩

@[simp] theorem neighbor_label {v w : V} (h : G.Adj v w) : c.neighbor v (c.label h)=w :=
  congrArg Subtype.val ((c.port v).apply_symm_apply _)

def linked (a b : V×Site) : Prop := ∃ i j : Fin 3,
  a.2=.port i ∧ b.2=.port j ∧ c.neighbor a.1 i=b.1 ∧ c.neighbor b.1 j=a.1

def graph : SimpleGraph (V×Site) where
  Adj a b := (a.1=b.1 ∧ internal a.2 b.2) ∨ c.linked a b
  symm.symm := by
    intro a b h
    rcases h with ⟨h₁,h₂⟩|⟨i,j,hi,hj,ha,hb⟩
    · exact Or.inl ⟨h₁.symm,internal_symm _ _ h₂⟩
    · exact Or.inr ⟨j,i,hj,hi,hb,ha⟩
  loopless := ⟨by
    rintro ⟨v,x⟩ (⟨_,h⟩|⟨i,_,_,_,he,_⟩)
    · cases x <;> exact h
    · have h : G.Adj v (c.neighbor v i) := (c.port v i).property
      rw [show c.neighbor v i=v from he] at h; exact h.ne rfl⟩

theorem outer {v w : V} (h : G.Adj v w) :
    c.graph.Adj (v,.port (c.label h)) (w,.port (c.label h.symm)) :=
  Or.inr ⟨_,_,rfl,rfl,c.neighbor_label _,c.neighbor_label _⟩

theorem forward (hc : 3≤Fintype.card V) (h : G.IsHamiltonian) : c.graph.IsHamiltonian := by
  classical
  obtain ⟨q,hq,ha⟩ := HamiltonianSpanningPermutation.of_cycle G hc h
  let input := fun v => c.label (show G.Adj v (q.symm v) by simpa using (ha (q.symm v)).symm)
  let output := fun v => c.label (ha v)
  have diff (v) : input v≠output v := by
    intro he
    have h' := congrArg (c.neighbor v) he
    simp only [input,output,neighbor_label] at h'
    have h₂ : (q^2) v=v := by simpa [pow_two,Perm.mul_apply] using (congrArg q h').symm
    have hd := (hq.pow_apply_eq (mem_univ v)).mp h₂
    rw [card_univ] at hd; have := Nat.le_of_dvd (by decide : 0<2) hd; omega
  let f := fun v => Equiv.ofBijective (path (input v) (output v)) (path_bijective _ _ (diff v))
  let E : HamiltonianBlockExpansion.Block (fun _ : V => 7) ≃ V×Site :=
    (Equiv.sigmaCongrRight f).trans (Equiv.sigmaEquivProd _ _)
  let p := HamiltonianBlockExpansion.lift q (fun _ => 7) (fun _ => by decide)
  obtain ⟨t,ht,hadj⟩ := HamiltonianBlockExpansion.transport E p
    (HamiltonianBlockExpansion.cyclic q hq _ _) c.graph.Adj (by
      rintro ⟨v,k⟩
      change c.graph.Adj (v,path (input v) (output v) k) (E (HamiltonianBlockExpansion.next q _ _ ⟨v,k⟩))
      by_cases hk : k.val+1<7
      · rw [HamiltonianBlockExpansion.next,dif_pos hk]
        exact Or.inl ⟨rfl,path_edges _ _ (diff v) k hk⟩
      · have eq : k=6 := Fin.ext (by have hi : k.val<7 := k.isLt; change k.val=6; omega)
        subst k
        change c.graph.Adj (v,.port (output v)) (q v,.port (input (q v)))
        simpa [input,output,label] using c.outer (ha v))
  apply HamiltonianSpanningPermutation.of_perm _ _ t ht hadj
  rw [Fintype.card_prod,show Fintype.card Site=7 by decide]; omega

end Cubic
end MunaroHexagon
