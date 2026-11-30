import GluonHardness.EncodedCountingGlobalGraphCoordinates
import GluonHardness.EncodedCountingColorMixerStripEndpoints
import GluonHardness.EncodedCountingColorMixerStripClasses

/-! Literal edge-list and class-list agreement, retaining enumeration and
parallel edge multiplicities exactly. -/
namespace EncodedCountingGlobalGraphSemantics
open CountingGlobalGraphCore EncodedCountingGlobalGraph EncodedCountingGlobalGraphCoordinates
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem vertices_eq (N M r : Nat) (table : List (Nat×Nat)) :
    vertices (((N,M),table),r)=vertexCount N M r := rfl

theorem edgeCount_eq (N M r : Nat) (table : List (Nat×Nat)) :
    EncodedCountingGlobalGraph.edgeCount (((N,M),table),r)=CountingGlobalGraphCore.edgeCount N M r := by
  simp only [EncodedCountingGlobalGraph.edgeCount,CountingGlobalGraphCore.edgeCount,
    CountingColorMixerStripGraph.edgeCount_eq,stripEdges]

theorem chainEntry_eq (N : Nat) (e : Nat) (i : Fin 37) :
    chainEntry N e i.val=((N*7+e*14+(CoalitionRibbonTiles.Chain.endpoints i).1.val,
      N*7+e*14+(CoalitionRibbonTiles.Chain.endpoints i).2.val),(chainClass i).val) := by
  have h : EncodedCoalition.chain.getD i.val ((0,0),0)=
      (((CoalitionRibbonTiles.Chain.endpoints i).1.val,(CoalitionRibbonTiles.Chain.endpoints i).2.val),
        (chainClass i).val) :=
    (show ∀i : Fin 37,EncodedCoalition.chain.getD i.val ((0,0),0)=
      (((CoalitionRibbonTiles.Chain.endpoints i).1.val,(CoalitionRibbonTiles.Chain.endpoints i).2.val),
        (chainClass i).val) by decide +kernel) i
  simp only [chainEntry,h]

theorem wheelEntry_eq (v : Nat) (i : Fin 55) :
    wheelEntry v i.val=((v*7+(CountingWheelGraph.graph.left i).val,
      v*7+(CountingWheelGraph.graph.right i).val),(CountingWheelGraph.classes i).val) := by
  simp only [wheelEntry,wheelTable,List.getD_ofFn_of_lt _ i.isLt]

theorem entry_eq (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (table : List (Nat×Nat))
    (ht : ∀d : Fin M × Fin 2,table.getD (finProdFinEquiv d).val (0,0)=((ι d).1.val,(ι d).2.val))
    (e : Edge N M r) :
    entry (((N,M),table),r) (edgeEnumeration N M r e).val=
      (((vertexEnumeration N M r (left ι r hr e)).val,
        (vertexEnumeration N M r (right ι r hr e)).val),(edgeClass r e).val) := by
  rcases e with ⟨v,i⟩|⟨e,i⟩|⟨d,i⟩
  · rw [edge_wheel]
    have hv := v.isLt
    have hi := i.isLt
    have hl : v.val*55+i.val<N*55 := by omega
    have hd : (v.val*55+i.val)/55=v.val := by omega
    have hm : (v.val*55+i.val)%55=i.val := by omega
    simp only [entry,if_pos hl,hd,hm,wheelEntry_eq,left,right,edgeClass,vertex_wheel]
  · rw [edge_chain]
    have he := e.isLt
    have hi := i.isLt
    have hn : ¬N*55+e.val*37+i.val<N*55 := by omega
    have hl : N*55+e.val*37+i.val<N*55+M*37 := by omega
    have hs : N*55+e.val*37+i.val-N*55=e.val*37+i.val := by omega
    have hd : (e.val*37+i.val)/37=e.val := by omega
    have hm : (e.val*37+i.val)%37=i.val := by omega
    simp only [entry,if_neg hn,if_pos hl,hs,hd,hm,chainEntry_eq,left,right,edgeClass,vertex_chain]
  · rw [edge_strip]
    have hi : i.val<stripEdges r := by simpa only [stripEdges,CountingColorMixerStripGraph.edgeCount_eq] using i.isLt
    have hp : 0<stripEdges r := by unfold stripEdges; omega
    have hn : ¬N*55+M*37+(finProdFinEquiv d).val*stripEdges r+i.val<N*55 := by omega
    have hn' : ¬N*55+M*37+(finProdFinEquiv d).val*stripEdges r+i.val<N*55+M*37 := by omega
    have hs : N*55+M*37+(finProdFinEquiv d).val*stripEdges r+i.val-(N*55+M*37)=
        (finProdFinEquiv d).val*stripEdges r+i.val := by omega
    have hd : ((finProdFinEquiv d).val*stripEdges r+i.val)/stripEdges r=(finProdFinEquiv d).val := by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt hi,Nat.zero_add]
    have hm : ((finProdFinEquiv d).val*stripEdges r+i.val)%stripEdges r=i.val := by
      rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hi]
    simp only [entry,if_neg hn,if_neg hn',hs,hd,hm,stripEntry,
      EncodedCountingColorMixerStripEndpoints.edge_eq (2*r-1) i,
      stripVertex_eq ι r hr table ht,←EncodedCountingColorMixerStripClasses.class_eq (2*r-1) i]
    rfl

theorem entry_numbered (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (table : List (Nat×Nat))
    (ht : ∀d : Fin M × Fin 2,table.getD (finProdFinEquiv d).val (0,0)=((ι d).1.val,(ι d).2.val))
    (e : Fin (CountingGlobalGraphCore.edgeCount N M r)) :
    entry (((N,M),table),r) e.val=(((graph ι r hr).left e |>.val,
      (graph ι r hr).right e |>.val),(classes r e).val) := by
  simpa only [Equiv.apply_symm_apply,graph,classes] using
    entry_eq ι r hr table ht ((edgeEnumeration N M r).symm e)

theorem data_length (x : Input) : (data x).length=EncodedCountingGlobalGraph.edgeCount x := by
  simp [data]

theorem data_eq (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (table : List (Nat×Nat))
    (ht : ∀d : Fin M × Fin 2,table.getD (finProdFinEquiv d).val (0,0)=((ι d).1.val,(ι d).2.val)) :
    data (((N,M),table),r)=List.ofFn (fun e : Fin (CountingGlobalGraphCore.edgeCount N M r)=>
      (((graph ι r hr).left e |>.val,(graph ι r hr).right e |>.val),(classes r e).val)) := by
  apply List.ext_getElem
  · simp [data_length]
    exact edgeCount_eq N M r table
  · intro i hi hj
    simpa [data,List.getElem_map,List.getElem_range] using entry_numbered ι r hr table ht ⟨i,by simpa using hj⟩

theorem compile_eq (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (table : List (Nat×Nat))
    (ht : ∀d : Fin M × Fin 2,table.getD (finProdFinEquiv d).val (0,0)=((ι d).1.val,(ι d).2.val)) :
    compile (((N,M),table),r)=(vertexCount N M r,
      (List.ofFn (fun e=>((graph ι r hr).left e |>.val,(graph ι r hr).right e |>.val)),
       List.ofFn (fun e : Fin (CountingGlobalGraphCore.edgeCount N M r)=>(classes r e).val))) := by
  simp only [compile,vertices_eq,data_eq ι r hr table ht,List.map_ofFn]
  rfl

theorem edges_length (x : Input) : (compile x).2.1.length=EncodedCountingGlobalGraph.edgeCount x := by
  simp [compile,data_length]

theorem classes_length (x : Input) : (compile x).2.2.length=EncodedCountingGlobalGraph.edgeCount x := by
  simp [compile,data_length]

theorem edges_lookup (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (table : List (Nat×Nat))
    (ht : ∀d : Fin M × Fin 2,table.getD (finProdFinEquiv d).val (0,0)=((ι d).1.val,(ι d).2.val))
    (e : Fin (CountingGlobalGraphCore.edgeCount N M r)) :
    (compile (((N,M),table),r)).2.1.getD e.val (0,0)=
      ((graph ι r hr).left e |>.val,(graph ι r hr).right e |>.val) := by
  rw [compile_eq ι r hr table ht]
  exact List.getD_ofFn_of_lt _ e.isLt _

theorem classes_lookup (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (table : List (Nat×Nat))
    (ht : ∀d : Fin M × Fin 2,table.getD (finProdFinEquiv d).val (0,0)=((ι d).1.val,(ι d).2.val))
    (e : Fin (CountingGlobalGraphCore.edgeCount N M r)) :
    (compile (((N,M),table),r)).2.2.getD e.val 0=(classes r e).val := by
  rw [compile_eq ι r hr table ht]
  exact List.getD_ofFn_of_lt _ e.isLt _

theorem endpoints_bound (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (table : List (Nat×Nat))
    (ht : ∀d : Fin M × Fin 2,table.getD (finProdFinEquiv d).val (0,0)=((ι d).1.val,(ι d).2.val))
    (edge : Nat×Nat) (he : edge∈(compile (((N,M),table),r)).2.1) :
    edge.1<vertices (((N,M),table),r) ∧ edge.2<vertices (((N,M),table),r) := by
  rw [compile_eq ι r hr table ht] at he
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
  exact ⟨((graph ι r hr).left i).isLt,((graph ι r hr).right i).isLt⟩

end EncodedCountingGlobalGraphSemantics
