import GluonHardness.ThreeLayerTrace

/-! Sign cancellation in the actual dipole trace for an arbitrary edge order
with a unique endpoint at which the distinguished edge occurs in the middle. -/
noncomputable section
namespace Color.ArbitraryCubicWord
open ThreeLayerTrace DipoleWordBounds DepolarizationMixing AdjointColor
open scoped BigOperators

variable {E : Type*} [Fintype E] [DecidableEq E] {v : ℕ}
def incident (ends : E → Fin v × Fin v) (x : Fin v) (a : E) :=
  (ends a).1=x ∨ (ends a).2=x

def atSite (ends : E → Fin v × Fin v) (edges : List E) (x : Fin v) : List E :=
  edges.filter (fun a => decide ((ends a).1=x ∨ (ends a).2=x))

private def leftBit (ends : E → Fin v × Fin v) (θ : E → Bool) (x : Fin v) (a : E) :=
  if (ends a).1=x then θ a else !(θ a)

private def flip (q : E) : (E → TermChoice) ≃ (E → TermChoice) where
  toFun := fun f a => if a=q then ((f a).1,!(f a).2) else f a
  invFun := fun f a => if a=q then ((f a).1,!(f a).2) else f a
  left_inv f := by funext a; by_cases h : a=q <;> simp [h]
  right_inv f := by funext a; by_cases h : a=q <;> simp [h]

private theorem step (ends : E → Fin v × Fin v) (hloop : ∀ a,(ends a).1≠(ends a).2)
    (f : E → TermChoice) (x : Fin v) (a : E) (O : LocalMatrix) (ha : incident ends x a) :
    siteStep (ends a) (f a) x O = sideMultiply (leftBit ends (fun k => (f k).2) x a)
      (adjointMatrix (f a).1) O := by
  rcases ha with h|h <;> subst x
  all_goals cases h : (f a).2 <;>
    simp [siteStep,localFactors,sideMultiply,leftBit,h,hloop a,(hloop a).symm]

private theorem trace_three (ends : E → Fin v × Fin v) (hloop : ∀ a,(ends a).1≠(ends a).2)
    (f : E → TermChoice) (edges : List E) (x : Fin v) {a b c : E}
    (hs : atSite ends edges x=[a,b,c]) :
    (fixedLocalWord ends f edges x).trace =
      orientationSign (leftBit ends (fun k => (f k).2) x b)*(3*Complex.I/4)*
        (interpret (G (f a).1 (f b).1 (f c).1):ℂ) := by
  have mem (k : E) (hk : k∈[a,b,c]) : incident ends x k := by
    rw [←hs] at hk
    unfold incident
    exact of_decide_eq_true (List.mem_filter.mp hk).2
  have skip (k : E) (h : decide ((ends k).1=x ∨ (ends k).2=x)=false) (O : LocalMatrix) :
      siteStep (ends k) (f k) x O=O := by
    have hn := of_decide_eq_false h
    simp only [not_or] at hn
    cases h : (f k).2 <;> simp [siteStep,localFactors,h,(Ne.symm hn.1),(Ne.symm hn.2)]
  unfold fixedLocalWord
  rw [foldr_filter_of_skip _ _ skip]
  change Matrix.trace ((atSite ends edges x).foldr (fun a O => siteStep (ends a) (f a) x O) 1) = _
  rw [hs]
  simp only [List.foldr_cons,List.foldr_nil,step _ hloop f x a _ (mem a (by simp)),
    step _ hloop f x b _ (mem b (by simp)),step _ hloop f x c _ (mem c (by simp))]
  exact orientedTriple_trace _ _ _ _ _ _

private theorem effect (ends : E → Fin v × Fin v) (hloop : ∀ a,(ends a).1≠(ends a).2)
    (f : E → TermChoice) (edges : List E) (x : Fin v) (q : E)
    (h3 : (atSite ends edges x).length=3) :
    (fixedLocalWord ends (flip q f) edges x).trace =
      (if (atSite ends edges x)[1]?=some q then (-1:ℂ) else 1) *
        (fixedLocalWord ends f edges x).trace := by
  obtain ⟨a,b,c,hs⟩ : ∃ a b c,atSite ends edges x=[a,b,c] := by
    let l := atSite ends edges x
    change l.length=3 at h3
    exact ⟨l[0]'(by omega),l[1]'(by omega),l[2]'(by omega),by
      change l=_
      apply List.ext_getElem
      · simpa using h3
      · intro j hj _; have : j<3 := by omega
        interval_cases j <;> rfl⟩
  rw [trace_three ends hloop _ _ _ hs,trace_three ends hloop _ _ _ hs,hs]
  have colors (k : E) : ((flip q f) k).1 = (f k).1 := by
    by_cases h : k=q <;> simp [flip,h]
  simp only [colors,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq]
  by_cases hb : b=q
  · subst b
    cases hf : (f q).2 <;> by_cases hh : (ends q).1=x <;>
      simp [flip,leftBit,orientationSign,hf,hh]
  · simp [hb,flip,leftBit]

theorem trace_zero (ends : E → Fin v × Fin v) (hloop : ∀ a,(ends a).1≠(ends a).2)
    (edges : List E) (hn : edges.Nodup) (ha : ∀ a,a∈edges)
    (h3 : ∀ x,(atSite ends edges x).length=3) (q : E)
    (hmid : ∃! x, (atSite ends edges x)[1]?=some q) :
    Matrix.trace (wordObservable (edges.map ends)) = 0 := by
  rw [word_trace_edge_expansion ends edges hn ha]
  obtain ⟨x,hx,hu⟩ := hmid
  let F (f : E → TermChoice) := ∏ y,(fixedLocalWord ends f edges y).trace
  have sign : (∏ y : Fin v, if (atSite ends edges y)[1]?=some q then (-1:ℂ) else 1) = -1 := by
    rw [Finset.prod_eq_single x]
    · simp [hx]
    · intro y _ hy; exact if_neg (fun h => hy (hu y h))
    · simp
  have neg (f : E → TermChoice) : F (flip q f) = -F f := by
    simp only [F,effect ends hloop f edges _ q (h3 _),Finset.prod_mul_distrib,sign,neg_one_mul]
  have eqn := (flip q).sum_comp F
  simp only [neg,Finset.sum_neg_distrib] at eqn
  change ∑ f, F f=0
  linear_combination -eqn/2


private def portEdge {e : ℕ} (g : ClosedColorGraph.CubicGraph v e) (x : Fin v) (p : Fin 3) :=
  (g.incidence (x,p)).1

private theorem ports_at {e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (x : Fin v) (a : Fin e) : incident (edgeEnds g) x a ↔ ∃ p, portEdge g x p=a := by
  have hit (s : Fin 2) : portEdge g (g.incidence.symm (a,s)).1 (g.incidence.symm (a,s)).2 = a := by
    simp [portEdge]
  constructor
  · rintro (h|h)
    · subst x; exact ⟨_,hit 0⟩
    · subst x; exact ⟨_,hit 1⟩
  · rintro ⟨p,h⟩
    let s := (g.incidence (x,p)).2
    have eqi : g.incidence.symm (a,s) = (x,p) := by rw [←h]; simp [s,portEdge]
    have hs : s=0 ∨ s=1 := (by decide : ∀ r : Fin 2,r=0 ∨ r=1) s
    rcases hs with hs|hs
    · left; rw [hs] at eqi; exact congrArg Prod.fst eqi
    · right; rw [hs] at eqi; exact congrArg Prod.fst eqi

private theorem port_injective {e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (hl : ∀ a,(edgeEnds g a).1≠(edgeEnds g a).2) (x : Fin v) : Function.Injective (portEdge g x) := by
  intro p q he
  let a := portEdge g x p
  let s := (g.incidence (x,p)).2
  let u := (g.incidence (x,q)).2
  have hp : g.incidence.symm (a,s) = (x,p) := by simp [a,s,portEdge]
  have hq : g.incidence.symm (a,u) = (x,q) := by
    change g.incidence.symm (portEdge g x p,_) = _
    rw [he]; simp [u,portEdge]
  by_cases h : s=u
  · rw [h,hq] at hp; exact (congrArg Prod.snd hp).symm
  · exfalso; apply hl a
    have hs : s=0 ∨ s=1 := (by decide : ∀ r : Fin 2,r=0 ∨ r=1) s
    have hu : u=0 ∨ u=1 := (by decide : ∀ r : Fin 2,r=0 ∨ r=1) u
    rcases hs with hs|hs <;> rcases hu with hu|hu
    all_goals rw [hs] at hp h; rw [hu] at hq h
    all_goals first | exact (h rfl).elim | exact (congrArg Prod.fst hp).trans (congrArg Prod.fst hq).symm |
      exact (congrArg Prod.fst hq).trans (congrArg Prod.fst hp).symm

theorem cubic_incident_length {e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (hl : ∀ a,(edgeEnds g a).1≠(edgeEnds g a).2)
    (edges : List (Fin e)) (hn : edges.Nodup) (ha : ∀ i,i∈edges) (x : Fin v) :
    (atSite (edgeEnds g) edges x).length=3 := by
  have hs : (atSite (edgeEnds g) edges x).toFinset = Finset.univ.image (portEdge g x) := by
    ext a
    simp only [List.mem_toFinset,atSite,List.mem_filter,ha,true_and,decide_eq_true_eq,
      Finset.mem_image,Finset.mem_univ]
    simpa only [incident,and_self_left,true_and] using ports_at g x a
  have nd : (atSite (edgeEnds g) edges x).Nodup := hn.filter _
  rw [←List.toFinset_card_of_nodup nd,hs,Finset.card_image_of_injective _ (port_injective g hl x)]
  simp

theorem graph_trace_zero {e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (hl : ∀ a,(edgeEnds g a).1≠(edgeEnds g a).2) (edges : List (Fin e))
    (hn : edges.Nodup) (ha : ∀ a,a∈edges) (q : Fin e)
    (hm : ∃! x, (atSite (edgeEnds g) edges x)[1]?=some q) :
    Matrix.trace (wordObservable (edges.map (edgeEnds g))) = 0 :=
  trace_zero _ hl edges hn ha (cubic_incident_length g hl edges hn ha) q hm

#print axioms graph_trace_zero

end Color.ArbitraryCubicWord
