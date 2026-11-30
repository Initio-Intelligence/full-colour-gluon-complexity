import GluonHardness.EncodedOrderedCNF
import Mathlib.Data.List.NodupEquivFin

/-! Tagged positions of the literal ordered-CNF edge list. Edge kinds stay
distinct even when a singleton variable makes pair/cycle endpoints coincide. -/
namespace SourceCountingReduction.CNFOrderedRibbonCompiler
open EncodedCNFIndependent

def keyTags (os : List Occurrence) (o : Nat) : List Nat :=
  let ps := (List.range os.length).filter (fun p=>decide
    (o<p ∧ (os.getD o (0,(0,false))).1=(os.getD p (0,(0,false))).1))
  [0,1,2] ++ ps.map (fun p=>p+3)

def keys (os : List Occurrence) : List (Nat × Nat) :=
  (List.range os.length).flatMap (fun o=>(keyTags os o).map (fun j=>(o,j)))

def decodeEdge (os : List Occurrence) (table : List Nat) (k : Nat × Nat) : Edge :=
  if k.2=0 then pairEdge k.1 else
  if k.2=1 then EncodedOrderedCNF.cycleEdge table k.1 else
  if k.2=2 then literalEdge os k.1 else (3*k.1+2,3*(k.2-3)+2)

theorem decodeEdge_clique (os : List Occurrence) (table : List Nat) (o p : Nat) :
    decodeEdge os table (o,p+3)=(3*o+2,3*p+2) := by
  have h1 : p+3≠1 := by omega
  have h2 : p+3≠2 := by omega
  simp [decodeEdge,h1,h2]

theorem graph_eq_keys (os : List Occurrence) (table : List Nat) :
    EncodedOrderedCNF.graph os table=(keys os).map (decodeEdge os table) := by
  simp only [EncodedOrderedCNF.graph,keys,List.map_flatMap,List.map_map]
  apply List.flatMap_congr
  intro o ho
  simp only [keyTags,List.map_append,List.map_cons,List.map_nil,Function.comp_def]
  change [pairEdge o,EncodedOrderedCNF.cycleEdge table o,literalEdge os o]++clauseEdges os o =
    [pairEdge o,EncodedOrderedCNF.cycleEdge table o,literalEdge os o]++_
  congr 1
  simp only [clauseEdges,List.map_map,Function.comp_def,decodeEdge_clique]

theorem keyTags_nodup (os : List Occurrence) (o : Nat) : (keyTags os o).Nodup := by
  rw [keyTags,List.nodup_append']
  refine ⟨by decide,?_,?_⟩
  · exact ((List.nodup_range (n:=os.length)).filter _).map (fun a b h=>by omega)
  · intro a ha hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    omega

theorem keys_nodup (os : List Occurrence) : (keys os).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro o ho
    exact (keyTags_nodup os o).map (fun a b h=>congrArg Prod.snd h)
  · exact (List.nodup_range (n:=os.length)).imp (fun {a b} hab x ha hb=>by
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      obtain ⟨v,hv,h⟩ := List.mem_map.mp hb
      exact hab (congrArg Prod.fst h).symm)

theorem mem_keys (os : List Occurrence) (k : Nat × Nat) :
    k∈keys os ↔ k.1<os.length ∧ k.2∈keyTags os k.1 := by
  rcases k with ⟨o,j⟩
  simp [keys,List.mem_flatMap,List.mem_map,Prod.mk.injEq]

theorem key_base_mem (os : List Occurrence) (o : Fin os.length) (j : Fin 3) :
    (o.val,j.val)∈keys os := by
  rw [mem_keys]
  refine ⟨o.isLt,?_⟩
  apply List.mem_append_left
  fin_cases j <;> simp

theorem key_clique_mem (os : List Occurrence) (o p : Fin os.length)
    (hop : o<p) (hc : (os.get o).1=(os.get p).1) : (o.val,p.val+3)∈keys os := by
  rw [mem_keys]
  refine ⟨o.isLt,List.mem_append_right _ ?_⟩
  apply List.mem_map.mpr
  refine ⟨p.val,?_,rfl⟩
  simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨p.isLt,hop,by simpa only [List.getD_eq_getElem _ _ o.isLt,
    List.getD_eq_getElem _ _ p.isLt,List.get_eq_getElem] using hc⟩

def keyEquiv (os : List Occurrence) : Fin (keys os).length ≃ {k // k∈keys os} :=
  (keys_nodup os).getEquiv (keys os)

theorem graph_length (os : List Occurrence) (table : List Nat) :
    (EncodedOrderedCNF.graph os table).length=(keys os).length := by
  rw [graph_eq_keys,List.length_map]

def compiledKeyEquiv (os : List Occurrence) (table : List Nat) :
    Fin (EncodedOrderedCNF.graph os table).length ≃ {k // k∈keys os} :=
  (finCongr (graph_length os table)).trans (keyEquiv os)

theorem compiledKey_lookup (os : List Occurrence) (table : List Nat)
    (i : Fin (EncodedOrderedCNF.graph os table).length) :
    (EncodedOrderedCNF.graph os table).get i=
      decodeEdge os table (compiledKeyEquiv os table i).val := by
  change (EncodedOrderedCNF.graph os table)[i.val] =
    decodeEdge os table ((keys os)[i.val]'(by rw [←graph_length os table]; exact i.isLt))
  have h := congrArg (fun l : List Edge=>l.getD i.val (0,0)) (graph_eq_keys os table)
  rw [List.getD_eq_getElem _ _ i.isLt,
    List.getD_eq_getElem _ _ (by rw [List.length_map,←graph_length os table]; exact i.isLt)] at h
  simpa only [List.getElem_map] using h

#print axioms keys_nodup
#print axioms compiledKey_lookup
end SourceCountingReduction.CNFOrderedRibbonCompiler
