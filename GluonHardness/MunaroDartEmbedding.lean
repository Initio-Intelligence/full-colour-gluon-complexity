import GluonHardness.MunaroRibbonFaces
import Mathlib.Combinatorics.SimpleGraph.Dart

noncomputable section
namespace MunaroHexagon.Ribbon
open Equiv SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (c : Cubic G)

def oldDarts : Old V ≃ G.Dart where
  toFun d := ⟨(d.1,c.neighbor d.1 d.2),(c.port _ _).property⟩
  invFun d := (d.fst,c.label d.adj)
  left_inv := by rintro ⟨v,i⟩; exact Prod.ext rfl ((c.port v).symm_apply_apply i)
  right_inv d := Dart.ext _ _ (Prod.ext rfl (c.neighbor_label _))

theorem old_symm (d : Old V) : oldDarts c (oldFlip c d)=(oldDarts c d).symm :=
  Dart.ext _ _ (Prod.ext rfl (c.neighbor_label _))

def slotIndex (i : Fin 3) : Fin 7 → Fin 3 := ![2,1,1,0,2,back i,0]
def key (p : Fin 3 × Fin 7) : Site × Fin 3 :=
  ((source ((((),p.1),p.2) : D Unit)).2,slotIndex p.1 p.2)

def keyEquiv : (Fin 3 × Fin 7) ≃ Site × Fin 3 :=
  Equiv.ofBijective key (by decide)

def slotsEquiv : D V ≃ Old (V×Site) :=
  (Equiv.prodAssoc V (Fin 3) (Fin 7)).trans
    ((Equiv.prodCongr (Equiv.refl V) keyEquiv).trans (Equiv.prodAssoc V Site (Fin 3)).symm)

def implantDarts : D V ≃ c.graph.Dart := slotsEquiv.trans (oldDarts c.implantCubic)

theorem implant_source (z : D V) : (implantDarts c z).fst=source z := rfl

theorem implant_target (z : D V) : (implantDarts c z).snd=source (flip c z) := by
  obtain ⟨⟨v,i⟩,j⟩ := z
  fin_cases j
  · rfl
  all_goals fin_cases i <;> rfl

theorem implant_symm (z : D V) : implantDarts c (flip c z)=(implantDarts c z).symm := by
  apply Dart.ext
  apply Prod.ext
  · exact (implant_target c z).symm
  · rw [implant_target]
    exact congrArg source (reverse_reverse c z)

end MunaroHexagon.Ribbon
