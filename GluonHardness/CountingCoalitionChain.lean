import GluonHardness.CountingCoalitionTransfer
import GluonHardness.CoalitionEdgeGadget

/-! Exact maximum-score fibers of the literal fourteen-vertex beta-alpha-beta
edge chain, with all four boundary colors fixed. Ten genuine internal colors
are bijectively split into the two intermediate boundary pairs and the three
local internal pairs; no supplied graph-count identity is assumed. -/
namespace CountingCoalitionChain
open CoalitionLocalGadget CountingCoalitionLocal
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
abbrev Pair (q : Nat) := Fin q×Fin q
abbrev FivePairs (α : Type) := (α×α)×(α×α)×(α×α)×(α×α)×(α×α)

def pack {α : Type} (x : Fin 10→α) : FivePairs α :=
  ((x 0,x 1),(x 2,x 3),(x 4,x 5),(x 6,x 7),(x 8,x 9))
def unpack {α : Type} (z : FivePairs α) : Fin 10→α :=
  ![z.1.1,z.1.2,z.2.1.1,z.2.1.2,z.2.2.1.1,z.2.2.1.2,
    z.2.2.2.1.1,z.2.2.2.1.2,z.2.2.2.2.1,z.2.2.2.2.2]

def fivePairEquiv (α : Type) : (Fin 10→α)≃FivePairs α where
  toFun := pack
  invFun := unpack
  left_inv := by intro x; funext i; fin_cases i <;> rfl
  right_inv := by intro z; rcases z with ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩,⟨i,j⟩⟩; rfl

def assemble {α : Type} (a b c d : α) (x : Fin 10→α) : Fin 14→α :=
  ![a,b,x 0,x 1,x 2,x 3,c,d,x 4,x 5,x 6,x 7,x 8,x 9]
def interior {α : Type} (z : Fin 14→α) : Fin 10→α :=
  ![z 2,z 3,z 4,z 5,z 8,z 9,z 10,z 11,z 12,z 13]

 theorem interior_assemble {α : Type} (a b c d : α) (x : Fin 10→α) :
    interior (assemble a b c d x)=x := by funext i; fin_cases i <;> rfl

 theorem assemble_interior {α : Type} (a b c d : α) (z : Fin 14→α)
    (hz : z 0=a ∧ z 1=b ∧ z 6=c ∧ z 7=d) : assemble a b c d (interior z)=z := by
  funext i
  fin_cases i <;> simp_all [assemble,interior]

 theorem edge_max_iff {α : Type} [DecidableEq α] (z : Fin 14→α) :
    edgeScore z=16 ↔
      beta ![z 0,z 1,z 8,z 9,z 2,z 3]=5 ∧
      alpha ![z 2,z 3,z 10,z 11,z 4,z 5]=6 ∧
      beta ![z 4,z 5,z 12,z 13,z 6,z 7]=5 := by
  have h1 := (certificate ![z 0,z 1,z 8,z 9,z 2,z 3]).2.1
  have h2 := (certificate ![z 2,z 3,z 10,z 11,z 4,z 5]).1
  have h3 := (certificate ![z 4,z 5,z 12,z 13,z 6,z 7]).2.1
  unfold edgeScore
  omega

 theorem assemble_max_iff {α : Type} [DecidableEq α] (a b c d : α) (x : Fin 10→α) :
    edgeScore (assemble a b c d x)=16 ↔
      beta ![a,b,x 4,x 5,x 0,x 1]=5 ∧
      alpha ![x 0,x 1,x 6,x 7,x 2,x 3]=6 ∧
      beta ![x 2,x 3,x 8,x 9,c,d]=5 := by
  exact edge_max_iff (assemble a b c d x)

abbrev FullFiber {q : Nat} (a b c d : Fin q) :=
  {z : Fin 14→Fin q // (z 0=a ∧ z 1=b ∧ z 6=c ∧ z 7=d) ∧ edgeScore z=16}
abbrev InternalFiber {q : Nat} (a b c d : Fin q) :=
  {x : Fin 10→Fin q // edgeScore (assemble a b c d x)=16}

noncomputable def boundaryEquiv {q : Nat} (a b c d : Fin q) : InternalFiber a b c d≃FullFiber a b c d where
  toFun x := ⟨assemble a b c d x.1,⟨by simp [assemble],x.2⟩⟩
  invFun z := ⟨interior z.1,by rw [assemble_interior a b c d z.1 z.2.1]; exact z.2.2⟩
  left_inv := by intro x; apply Subtype.ext; exact interior_assemble a b c d x.1
  right_inv := by intro z; apply Subtype.ext; exact assemble_interior a b c d z.1 z.2.1

abbrev BetaFiber {q : Nat} (u v : Pair q) :=
  {xy : Pair q // beta ![u.1,u.2,xy.1,xy.2,v.1,v.2]=5}
abbrev AlphaFiber {q : Nat} (u v : Pair q) :=
  {xy : Pair q // alpha ![u.1,u.2,xy.1,xy.2,v.1,v.2]=6}
abbrev ChainFiber {q : Nat} (a b c d : Fin q) :=
  Σu : Pair q,Σv : Pair q,BetaFiber (a,b) u×AlphaFiber u v×BetaFiber v (c,d)

noncomputable def chainEquiv {q : Nat} (a b c d : Fin q) : InternalFiber a b c d≃ChainFiber a b c d where
  toFun x :=
    let h := (assemble_max_iff a b c d x.1).mp x.2
    ⟨(x.1 0,x.1 1),(x.1 2,x.1 3),⟨(x.1 4,x.1 5),h.1⟩,
      ⟨(x.1 6,x.1 7),h.2.1⟩,⟨(x.1 8,x.1 9),h.2.2⟩⟩
  invFun z := ⟨unpack (z.1,z.2.1,z.2.2.1.1,z.2.2.2.1.1,z.2.2.2.2.1),by
    apply (assemble_max_iff a b c d _).mpr
    exact ⟨z.2.2.1.2,z.2.2.2.1.2,z.2.2.2.2.2⟩⟩
  left_inv := by intro x; apply Subtype.ext; exact (fivePairEquiv (Fin q)).left_inv x.1
  right_inv := by
    rintro ⟨⟨u1,u2⟩,⟨v1,v2⟩,⟨⟨l1,l2⟩,hl⟩,⟨⟨m1,m2⟩,hm⟩,⟨⟨r1,r2⟩,hr⟩⟩
    rfl

noncomputable def edgeCount {q : Nat} (a b c d : Fin q) : Nat := Fintype.card (FullFiber a b c d)

 theorem edgeCount_eq {q : Nat} (a b c d : Fin q) :
    edgeCount a b c d=∑u : Pair q,∑v : Pair q,
      betaCount q a b u.1 u.2*alphaCount q u.1 u.2 v.1 v.2*betaCount q v.1 v.2 c d := by
  classical
  unfold edgeCount
  rw [Fintype.card_congr ((boundaryEquiv a b c d).symm.trans (chainEquiv a b c d))]
  simp only [ChainFiber,Fintype.card_sigma,Fintype.card_prod,BetaFiber,AlphaFiber,
    betaCount,alphaCount,mul_assoc]

theorem edgeCount_rat_eq {q : Nat} (a b c d : Fin q) :
    (edgeCount a b c d : Rat)=∑u : Pair q,∑v : Pair q,
      (betaCount q a b u.1 u.2 : Rat)*(alphaCount q u.1 u.2 v.1 v.2 : Rat)*
        (betaCount q v.1 v.2 c d : Rat) := by
  exact_mod_cast edgeCount_eq a b c d

#print axioms fivePairEquiv
#print axioms edge_max_iff
#print axioms edgeCount_eq
end CountingCoalitionChain
