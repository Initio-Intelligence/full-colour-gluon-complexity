import GluonHardness.EncodedCountingGlobalGraph
import GluonHardness.CountingGlobalGraphTerminals

/-! Exact numeric vertex and edge positions of the literal global graph. -/
namespace EncodedCountingGlobalGraphCoordinates
open CountingGlobalGraphCore CountingGlobalGraphTerminals EncodedCountingGlobalGraph
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem vertex_wheel (N M r : Nat) (v : Fin N) (i : Fin 7) :
    (vertexEnumeration N M r (.inl (v,i))).val=v.val*7+i.val := by
  change i.val+7*v.val=_
  omega

theorem vertex_chain (N M r : Nat) (e : Fin M) (i : Fin 14) :
    (vertexEnumeration N M r (.inr (.inl (e,i)))).val=N*7+e.val*14+i.val := by
  change N*7+(i.val+14*e.val)=_
  omega

theorem vertex_interior (N M r : Nat) (d : Fin M × Fin 2) (i : Fin (12*r-2)) :
    (vertexEnumeration N M r (.inr (.inr (d,i)))).val=
      N*7+M*14+(finProdFinEquiv d).val*(12*r-2)+i.val := by
  change N*7+(M*14+(i.val+(12*r-2)*(finProdFinEquiv d).val))=_
  ring

theorem edge_wheel (N M r : Nat) (v : Fin N) (i : Fin 55) :
    (edgeEnumeration N M r (.inl (v,i))).val=v.val*55+i.val := by
  change i.val+55*v.val=_
  omega

theorem edge_chain (N M r : Nat) (e : Fin M) (i : Fin 37) :
    (edgeEnumeration N M r (.inr (.inl (e,i)))).val=N*55+e.val*37+i.val := by
  change N*55+(i.val+37*e.val)=_
  omega

theorem edge_strip (N M r : Nat) (d : Fin M × Fin 2)
    (i : Fin (CountingColorMixerStripGraph.edgeCount (2*r-1))) :
    (edgeEnumeration N M r (.inr (.inr (d,i)))).val=
      N*55+M*37+(finProdFinEquiv d).val*stripEdges r+i.val := by
  change N*55+(M*37+(i.val+CountingColorMixerStripGraph.edgeCount (2*r-1)*(finProdFinEquiv d).val))=_
  simp only [CountingColorMixerStripGraph.edgeCount_eq]
  unfold stripEdges
  ring

theorem stripInterior_numeric (N M r : Nat) (table : List (Nat×Nat)) (hr : 0<r)
    (d : Fin M × Fin 2) (i : Fin (12*r-2)) :
    stripVertex (((N,M),table),r) (finProdFinEquiv d).val
      (CountingStripTerminals.interior r hr i).val=
        N*7+M*14+(finProdFinEquiv d).val*(12*r-2)+i.val := by
  have hi := i.isLt
  have hv : 2≤(CountingStripTerminals.interior r hr i).val ∧
      (CountingStripTerminals.interior r hr i).val≠12*r-1 ∧
      (CountingStripTerminals.interior r hr i).val≠12*r-4 := by
    unfold CountingStripTerminals.interior
    split_ifs <;> simp only <;> omega
  simp only [stripVertex,show ¬((CountingStripTerminals.interior r hr i).val=0 ∨
    (CountingStripTerminals.interior r hr i).val=1) by omega,
    show ¬((CountingStripTerminals.interior r hr i).val=12*r-1 ∨
    (CountingStripTerminals.interior r hr i).val=12*r-4) by omega,ite_false]
  congr 1
  unfold CountingStripTerminals.interior
  split_ifs <;> simp only <;> split_ifs <;> omega

theorem stripTerminal_numeric (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (table : List (Nat×Nat))
    (ht : ∀d : Fin M × Fin 2,table.getD (finProdFinEquiv d).val (0,0)=((ι d).1.val,(ι d).2.val))
    (d : Fin M × Fin 2) (t : Fin 4) :
    stripVertex (((N,M),table),r) (finProdFinEquiv d).val
      (terminalVertex r hr t).val=
        (vertexEnumeration N M r (terminalLabel ι r d t)).val := by
  have hd : (finProdFinEquiv d).val%2=d.2.val := by
    change (d.2.val+2*d.1.val)%2=d.2.val
    have hs := d.2.isLt
    omega
  have he : (finProdFinEquiv d).val/2=d.1.val := by
    change (d.2.val+2*d.1.val)/2=d.1.val
    have hs := d.2.isLt
    omega
  change stripVertex (((N,M),table),r) (finProdFinEquiv d).val (![0,1,12*r-1,12*r-4] t)=_
  have ha : 12*r-1≠0 := by omega
  have hb : 12*r-1≠1 := by omega
  have hc : 12*r-4≠0 := by omega
  have hd' : 12*r-4≠1 := by omega
  have he' : 12*r-4≠12*r-1 := by omega
  fin_cases t
  all_goals
    dsimp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
    unfold stripVertex
    rw [ht d]
    simp only [hd,he]
    rcases d with ⟨e,s⟩
    fin_cases s
    all_goals
      simp [ha,hb,hc,hd',he',terminalLabel,wheelPort,portSide,chainPort,vertex_wheel,vertex_chain,
        EncodedCoalition.corner,CoalitionLocalGadget.corner,CoalitionLocalGadget.nextCorner]
      <;> omega

theorem stripVertex_eq (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (table : List (Nat×Nat))
    (ht : ∀d : Fin M × Fin 2,table.getD (finProdFinEquiv d).val (0,0)=((ι d).1.val,(ι d).2.val))
    (d : Fin M × Fin 2) (v : Fin (CountingColorMixerStripGraph.vertexCount (2*r-1))) :
    stripVertex (((N,M),table),r) (finProdFinEquiv d).val v.val=
      (vertexEnumeration N M r (stripLabel ι r hr d v)).val := by
  obtain ⟨a,rfl⟩ := (CountingStripTerminals.stripEquiv r hr).symm.surjective v
  rcases a with t|i
  · have hh : (CountingStripTerminals.stripEquiv r hr).symm (.inl t)=terminalVertex r hr t := by
      rw [←terminal_split r hr t,Equiv.symm_apply_apply]
    rw [hh,strip_terminal]
    exact stripTerminal_numeric ι r hr table ht d t
  · rw [strip_interior,vertex_interior]
    exact stripInterior_numeric N M r table hr d i

end EncodedCountingGlobalGraphCoordinates
