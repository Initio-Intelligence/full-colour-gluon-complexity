import GluonHardness.PathTransfer

/-! Finite proper vertex sequences and actual complete-graph walks. -/
namespace PathSequenceColoring
open SimpleGraph

def sequenceWalk {q : Nat} : (l : Nat) → (c : Fin (l+1) → Fin q) →
    (∀ i : Fin l,c i.castSucc≠c i.succ) → (⊤ : SimpleGraph (Fin q)).Walk (c 0) (c (Fin.last l))
  | 0,_,_ => Walk.nil
  | l+1,c,h => Walk.cons (h 0)
      (sequenceWalk l (fun i => c i.succ) (fun i => h i.succ))

theorem sequenceWalk_length {q : Nat} (l : Nat) (c : Fin (l+1) → Fin q)
    (h : ∀ i : Fin l,c i.castSucc≠c i.succ) : (sequenceWalk l c h).length=l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change (sequenceWalk l (fun i => c i.succ) (fun i => h i.succ)).length+1=l+1
    rw [ih]

theorem sequenceWalk_getVert {q : Nat} (l : Nat) (c : Fin (l+1) → Fin q)
    (h : ∀ i : Fin l,c i.castSucc≠c i.succ) (i : Fin (l+1)) :
    (sequenceWalk l c h).getVert i.val=c i := by
  induction l with
  | zero => fin_cases i; rfl
  | succ l ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · exact ih (fun i => c i.succ) (fun i => h i.succ) i

abbrev Sequences (q l : Nat) (a b : Fin q) :=
  {c : Fin (l+1) → Fin q // c 0=a ∧ c (Fin.last l)=b ∧ ∀ i : Fin l,c i.castSucc≠c i.succ}

def toWalk {q l : Nat} {a b : Fin q} (c : Sequences q l a b) : PathTransfer.EndpointColorings q l a b :=
  ⟨(sequenceWalk l c.val c.property.2.2).copy c.property.1 c.property.2.1, by
    rw [Walk.length_copy,sequenceWalk_length]⟩

def fromWalk {q l : Nat} {a b : Fin q} (p : PathTransfer.EndpointColorings q l a b) :
    Sequences q l a b :=
  ⟨fun i => p.val.getVert i.val,by
    refine ⟨Walk.getVert_zero p.val,?_,?_⟩
    · simpa only [p.property,Fin.val_last] using Walk.getVert_length p.val
    · intro i
      simpa only [Fin.val_castSucc,Fin.val_succ,SimpleGraph.top_adj] using
        p.val.adj_getVert_succ (show i.val<p.val.length by rw [p.property]; exact i.isLt)⟩

def sequenceEquiv (q l : Nat) (a b : Fin q) : Sequences q l a b ≃ PathTransfer.EndpointColorings q l a b where
  toFun := toWalk
  invFun := fromWalk
  left_inv c := by
    apply Subtype.ext
    funext i
    change ((sequenceWalk l c.val c.property.2.2).copy c.property.1 c.property.2.1).getVert i.val=c.val i
    rw [Walk.getVert_copy,sequenceWalk_getVert]
  right_inv p := by
    apply Subtype.ext
    apply Walk.ext_getVert_le_length
    · exact (toWalk (fromWalk p)).property.trans p.property.symm
    · intro k hk
      have hk' : k<l+1 := by rw [(toWalk (fromWalk p)).property] at hk; omega
      change ((sequenceWalk l (fromWalk p).val (fromWalk p).property.2.2).copy
        (fromWalk p).property.1 (fromWalk p).property.2.1).getVert k=p.val.getVert k
      rw [Walk.getVert_copy]
      exact sequenceWalk_getVert l (fromWalk p).val (fromWalk p).property.2.2 ⟨k,hk'⟩

#print axioms sequenceEquiv
end PathSequenceColoring
