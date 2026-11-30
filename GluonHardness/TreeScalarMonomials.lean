import GluonHardness.SeparableTreeVertices
import GluonHardness.TreeDiagramCount

noncomputable section
namespace Color.TreeScalarMonomials
open SeparableTreeVertices TreeAmplitudeModel FourGluonSeed

/-- One component choice at each end leading into a child.
Each assignment selects one product of local scalar coefficients. -/
def Assignment {n : ℕ} : TreeAmplitudeModel.Tree n → Type
  | .leaf _ => Unit
  | .cubic t u => Component × Component × Assignment t × Assignment u
  | .quartic t u v => Component × Component × Component × Assignment t × Assignment u × Assignment v

instance finiteAssignments {n : ℕ} (t : TreeAmplitudeModel.Tree n) : Fintype (Assignment t) := by
  induction t with
  | leaf => exact inferInstanceAs (Fintype Unit)
  | cubic t u ht hu => exact inferInstanceAs (Fintype (Component × Component × Assignment t × Assignment u))
  | quartic t u v ht hu hv => exact inferInstanceAs (Fintype (Component × Component × Component × Assignment t × Assignment u × Assignment v))

def slots {n : ℕ} : TreeAmplitudeModel.Tree n → ℕ
  | .leaf _ => 0
  | .cubic t u => 2+slots t+slots u
  | .quartic t u v => 3+slots t+slots u+slots v

theorem cardinality {n : ℕ} (t : TreeAmplitudeModel.Tree n) : Fintype.card (Assignment t)=32^slots t := by
  induction t with
  | leaf => rfl
  | cubic t u ht hu =>
    change Fintype.card (Component × Component × Assignment t × Assignment u)=_
    simp [Fintype.card_prod,ht,hu,Component,slots,pow_add]; ring
  | quartic t u v ht hu hv =>
    change Fintype.card (Component × Component × Component × Assignment t × Assignment u × Assignment v)=_
    simp [Fintype.card_prod,ht,hu,hv,Component,slots,pow_add]; ring

theorem slots_bound {n : ℕ} (t : TreeAmplitudeModel.Tree n) : slots t+2≤2*t.leaves.length := by
  induction t with
  | leaf => simp [slots,Tree.leaves]
  | cubic t u ht hu => simp only [slots,Tree.leaves,List.length_append]; omega
  | quartic t u v ht hu hv => simp only [slots,Tree.leaves,List.length_append]; omega

def propFactor {n : ℕ} (p : Fin n → R4) (t : TreeAmplitudeModel.Tree n) (amputated : Bool) :=
  if amputated then 1 else (dot (t.momentum p) (t.momentum p))⁻¹

def weight {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex) :
    (t : TreeAmplitudeModel.Tree n) → Bool → Component → Assignment t → ℝ
  | .leaf i,_,o,_ => if o.1=c i then ε i o.2 else 0
  | .cubic t u,a,o,(i,j,s,h) =>
      propFactor p (.cubic t u) a*(leftWeight o i j (t.momentum p)+rightWeight o i j (u.momentum p))*
        (weight p ε c t false i s*weight p ε c u false j h)
  | .quartic t u v,a,o,(i,j,k,s,h,z) =>
      propFactor p (.quartic t u v) a*contact o i j k*
        (weight p ε c t false i s*weight p ε c u false j h*weight p ε c v false k z)

private theorem two {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex) (t u : TreeAmplitudeModel.Tree n) (a : Bool) (o : Component) :
    (∑ s : Assignment (.cubic t u),weight p ε c (.cubic t u) a o s)=
    propFactor p (.cubic t u) a *
      ∑ i : Component,∑ j : Component,(leftWeight o i j (t.momentum p)+rightWeight o i j (u.momentum p))*
        ((∑ s,weight p ε c t false i s)*(∑ h,weight p ε c u false j h)) := by
  change (∑ s : Component × Component × Assignment t × Assignment u,_)=_
  simp only [Fintype.sum_prod_type,weight]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum,mul_assoc]

private theorem three {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex) (t u v : TreeAmplitudeModel.Tree n) (a : Bool) (o : Component) :
    (∑ s : Assignment (.quartic t u v),weight p ε c (.quartic t u v) a o s)=
    propFactor p (.quartic t u v) a *
      ∑ i : Component,∑ j : Component,∑ k : Component,contact o i j k*
        ((∑ s,weight p ε c t false i s)*(∑ h,weight p ε c u false j h)*(∑ z,weight p ε c v false k z)) := by
  change (∑ s : Component × Component × Component × Assignment t × Assignment u × Assignment v,_)=_
  simp only [Fintype.sum_prod_type,weight,mul_assoc,←Finset.mul_sum,←Finset.sum_mul]

theorem expansion {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex) (t : TreeAmplitudeModel.Tree n) (a : Bool) (o : Component) :
    (∑ s,weight p ε c t a o s)=coord (if a then t.amputated p ε c else t.current p ε c) o := by
  induction t generalizing a o with
  | leaf i => by_cases h : o.1=c i <;> cases a <;> simp [weight,Tree.amputated,Tree.current,coord,h,cardinality,slots]
  | cubic t u ht hu =>
    rw [two]; simp only [ht,hu,Bool.false_eq_true,if_false]
    have he := SeparableTreeVertices.cubic o (t.momentum p) (u.momentum p) (t.current p ε c) (u.current p ε c)
    have hsum : (∑ i : Component,∑ j : Component,(leftWeight o i j (t.momentum p)+rightWeight o i j (u.momentum p))*
        (coord (t.current p ε c) i*coord (u.current p ε c) j))=coord (joinTwo (t.momentum p) (u.momentum p)
          (t.current p ε c) (u.current p ε c)) o := by
      rw [he]; apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hsum]; cases a <;> simp [propFactor,Tree.amputated,Tree.current,Tree.momentum,coord]
  | quartic t u v ht hu hv =>
    rw [three]; simp only [ht,hu,hv,Bool.false_eq_true,if_false,←SeparableTreeVertices.quartic]
    cases a <;> simp [propFactor,Tree.amputated,Tree.current,Tree.momentum,coord]

end Color.TreeScalarMonomials
