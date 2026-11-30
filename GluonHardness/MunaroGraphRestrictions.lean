import GluonHardness.MunaroLineEquivalence
import Mathlib.Combinatorics.SimpleGraph.Bipartite

namespace MunaroHexagon
open SimpleGraph

def slots : Site → Fin 3 → Option Site
  | .hub => fun i => some (.joint i)
  | .joint i => ![some (.port (i+1)),some (.port (i+2)),some .hub]
  | .port i => ![some (.joint (i+1)),some (.joint (i+2)),none]

theorem slots_injective (x : Site) : Function.Injective (slots x) := by decide +revert

theorem slots_internal (x y : Site) : (∃ i,slots x i=some y) ↔ internal x y := by
  decide +revert

theorem slots_external (x : Site) : (∃ i,slots x i=none) ↔ ∃ j,x=.port j := by
  decide +revert

namespace Cubic
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (c : Cubic G)

def portIndex : Site → Fin 3
  | .port i => i
  | _ => 0

def outside (v : V) (x : Site) : V×Site :=
  let i := portIndex x
  let h : G.Adj v (c.neighbor v i) := (c.port v i).property
  (c.neighbor v i,.port (c.label h.symm))

theorem outside_ne (v : V) (x : Site) : (c.outside v x).1≠v :=
  (c.port v (portIndex x)).property.ne.symm

def fill (v : V) (x : Site) : Option Site → V×Site
  | some y => (v,y)
  | none => c.outside v x

theorem fill_injective (v : V) (x : Site) : Function.Injective (c.fill v x) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact ((c.outside_ne v x) (congrArg Prod.fst h)).elim
  · exact ((c.outside_ne v x) (congrArg Prod.fst h).symm).elim
  · exact congrArg some (congrArg Prod.snd h)

theorem linked_iff (v : V) (x : Site) (b : V×Site) :
    c.linked (v,x) b ↔ (∃ i,x=.port i) ∧ c.outside v x=b := by
  obtain ⟨w,y⟩ := b
  constructor
  · rintro ⟨i,j,rfl,rfl,hw,hv⟩
    change c.neighbor v i=w at hw
    subst w
    have ht : G.Adj v (c.neighbor v i) := (c.port v i).property
    have inj : Function.Injective (c.neighbor (c.neighbor v i)) :=
      Subtype.val_injective.comp (c.port _).injective
    have hj : c.label ht.symm=j := inj ((c.neighbor_label _).trans hv.symm)
    exact ⟨⟨i,rfl⟩,Prod.ext rfl (congrArg Site.port hj)⟩
  · rintro ⟨⟨i,rfl⟩,he⟩
    have ht : G.Adj v (c.neighbor v i) := (c.port v i).property
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (c.neighbor v i,Site.port (c.label ht.symm))=(w,y) from he)
    exact ⟨i,_,rfl,rfl,rfl,c.neighbor_label _⟩

theorem neighbors (v : V) (x : Site) (b : V×Site) :
    (∃ i,c.fill v x (slots x i)=b) ↔ c.graph.Adj (v,x) b := by
  obtain ⟨w,y⟩ := b
  constructor
  · rintro ⟨i,hi⟩
    cases hs : slots x i with
    | none =>
      rw [hs] at hi
      exact Or.inr ((c.linked_iff ..).mpr ⟨(slots_external x).mp ⟨_,hs⟩,hi⟩)
    | some t =>
      rw [hs] at hi
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (v,t)=(w,y) from hi)
      exact Or.inl ⟨rfl,(slots_internal x t).mp ⟨_,hs⟩⟩
  · rintro (⟨hv,hadj⟩|h)
    · obtain ⟨i,hi⟩ := (slots_internal x y).mpr hadj
      exact ⟨i,by rw [hi]; exact Prod.ext hv rfl⟩
    · obtain ⟨hp,he⟩ := (c.linked_iff ..).mp h
      obtain ⟨i,hi⟩ := (slots_external x).mpr hp
      exact ⟨i,by rw [hi]; exact he⟩

noncomputable def implantCubic : Cubic c.graph where
  port := fun ⟨v,x⟩ => Equiv.ofBijective
    (fun i => (⟨c.fill v x (slots x i),(c.neighbors ..).mp ⟨i,rfl⟩⟩ : { b // c.graph.Adj (v,x) b }))
    ⟨fun _ _ h => slots_injective x (c.fill_injective v x (congrArg Subtype.val h)),
     fun ⟨_,hb⟩ => by obtain ⟨i,hi⟩ := (c.neighbors ..).mpr hb; exact ⟨i,Subtype.ext hi⟩⟩

def side (s : Fin 2) : Site → Fin 2
  | .joint _ => s+1
  | _ => s

theorem internal_side (s : Fin 2) (x y : Site) (h : internal x y) : side s x≠side s y := by
  decide +revert

theorem bipartite (h : G.IsBipartite) : c.graph.IsBipartite := by
  obtain ⟨col⟩ := h
  refine ⟨Coloring.mk (fun a => side (col a.1) a.2) ?_⟩
  rintro ⟨v,x⟩ ⟨w,y⟩ (⟨hv,hi⟩|⟨i,j,hi,hj,hw,_⟩)
  · change v=w at hv
    subst w; exact internal_side _ _ _ hi
  · change x=Site.port i at hi; change y=Site.port j at hj
    subst x; subst y
    apply col.valid
    have ha : G.Adj v (c.neighbor v i) := (c.port v i).property
    change c.neighbor v i=w at hw
    rwa [hw] at ha

end Cubic
end MunaroHexagon
