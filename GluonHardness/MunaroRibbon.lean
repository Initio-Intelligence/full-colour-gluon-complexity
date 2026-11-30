import GluonHardness.MunaroGraphRestrictions
import GluonHardness.ClauseRibbonOrbit

/-! Darts of the seven-site implant, indexed by the old port and one of seven
local roles. Roles 0,1,2 trace the old faces; roles 3,4,5,6 trace new squares. -/
noncomputable section
namespace MunaroHexagon.Ribbon
open Equiv SimpleGraph SourceCountingReduction.ClauseRibbon CombinatorialMap.EdgeInsertion
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (c : Cubic G)
abbrev Old (V : Type*) := V×Fin 3
abbrev D (V : Type*) := Old V × Fin 7

def across (d : Old V) : Old V :=
  let h : G.Adj d.1 (c.neighbor d.1 d.2) := (c.port d.1 d.2).property
  (c.neighbor d.1 d.2,c.label h.symm)

theorem across_across (d : Old V) : across c (across c d)=d := by
  obtain ⟨v,i⟩ := d
  let w := c.neighbor v i
  let h : G.Adj v w := (c.port v i).property
  let j := c.label h.symm
  have eq : c.neighbor w j=v := c.neighbor_label _
  apply Prod.ext
  · exact eq
  · have hv (u : V) (hu : G.Adj u w) (e : u=v) : c.label hu=i := by
      subst u
      apply (c.port v).injective
      apply Subtype.ext
      exact c.neighbor_label hu
    exact hv _ (c.port w j).property.symm eq

def oldFlip : Perm (Old V) := ⟨across c,across c,across_across c,across_across c⟩
def fwd (i : Fin 3) : Fin 3 := ![1,2,0] i
def back (i : Fin 3) : Fin 3 := ![2,0,1] i
def forward (d : Old V) : Old V := (d.1,fwd d.2)
def backward (d : Old V) : Old V := (d.1,back d.2)
def oldRot : Perm (Old V) where
  toFun d := forward d
  invFun d := backward d
  left_inv := by rintro ⟨v,i⟩; fin_cases i <;> rfl
  right_inv := by rintro ⟨v,i⟩; fin_cases i <;> rfl

def oldFace := (oldRot : Perm (Old V))*oldFlip c

def source (d : D V) : V×Site :=
  let i := d.1.2
  (d.1.1,(![.port i,.port i,.joint (back i),.port i,.joint (fwd i),.hub,.joint (back i)] : Fin 7 → Site) d.2)

def turn (z : D V) : D V :=
  let d := z.1
  ![(d,1),(d,3),(forward d,4),(d,0),(backward d,6),(forward d,5),(d,2)] z.2

theorem three_turns (z : D V) : turn (turn (turn z))=z := by
  obtain ⟨⟨v,i⟩,j⟩ := z
  fin_cases i <;> fin_cases j <;> rfl

def rot : Perm (D V) := ⟨turn,turn ∘ turn,three_turns,three_turns⟩

def reverse (z : D V) : D V :=
  let d := z.1
  ![(across c d,0),(d,6),(forward d,3),(backward d,2),(backward d,5),(forward d,4),(d,1)] z.2

theorem reverse_reverse (z : D V) : reverse c (reverse c z)=z := by
  obtain ⟨d,j⟩ := z
  fin_cases j
  · exact congrArg (fun a => (a,0)) (across_across c d)
  all_goals obtain ⟨v,i⟩ := d; fin_cases i <;> rfl

def flip : Perm (D V) := ⟨reverse c,reverse c,reverse_reverse c,reverse_reverse c⟩
def face := (rot : Perm (D V))*flip c

theorem face_step (d : Old V) (j : Fin 7) :
    face c (d,j)= ![(across c d,1),(d,2),(forward d,0),(d,4),(d,5),(d,6),(d,3)] j := by
  fin_cases j
  · rfl
  all_goals obtain ⟨v,i⟩ := d; fin_cases i <;> rfl

theorem edge_adj (z : D V) : c.graph.Adj (source z) (source (flip c z)) := by
  obtain ⟨⟨v,i⟩,j⟩ := z
  fin_cases j
  · exact Or.inr ⟨i,_,rfl,rfl,rfl,c.neighbor_label _⟩
  all_goals apply Or.inl; refine ⟨rfl,?_⟩; fin_cases i <;> first | trivial | exact fun h => by cases h

def rep (z : V×Site) : D V :=
  match z.2 with
  | .port i => ((z.1,i),0)
  | .joint i => ((z.1,fwd i),2)
  | .hub => ((z.1,0),5)

theorem source_rep (z : V×Site) : source (rep z)=z := by
  obtain ⟨v,x⟩ := z
  cases x with
  | port i => rfl
  | joint i => fin_cases i <;> rfl
  | hub => rfl

theorem source_rotation (z : D V) : source (rot z)=source z := by
  obtain ⟨⟨v,i⟩,j⟩ := z
  fin_cases i <;> fin_cases j <;> rfl

theorem rotation_reaches (z : D V) : rot.SameCycle (rep (source z)) z := by
  obtain ⟨⟨v,i⟩,j⟩ := z
  fin_cases i <;> fin_cases j <;> first
    | exact ⟨(0:ℤ),rfl⟩
    | exact ⟨(1:ℤ),rfl⟩
    | exact ⟨(2:ℤ),rfl⟩

def vertexEquiv : Cycles (rot : Perm (D V)) ≃ V×Site :=
  orbitLabelEquiv _ source rep source_rotation source_rep rotation_reaches

theorem vertices : orbitCount (rot : Perm (D V))=7*Fintype.card V := by
  have h := Fintype.card_congr (vertexEquiv (V:=V))
  simpa [orbitCount,Cycles,show Fintype.card Site=7 by decide,Nat.mul_comm] using h

end MunaroHexagon.Ribbon
