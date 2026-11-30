import GluonHardness.DecoratedRadix
import GluonHardness.ScalarProductMachine

namespace Color.DecoratedFactorStack
open FourGluonSeed TreeAmplitudeModel TreeScalarMonomials SeparableTreeVertices DecoratedDiagramWord
open BinaryScatteringPreparation ScalarFactorMachine ScalarProductField InclusiveScalarMonomials

abbrev Context := Momenta × ℕ × List ℕ × List ℕ
def context {n} (p : Momenta) (h : Fin n → Fin 2) (c : Fin n → ColorIndex) : Context :=
  (p,n,List.ofFn (fun i => (h i).val),List.ofFn (fun i => (c i).val))

/-- Current leaf list, minimum, canonical-order flag, outgoing component,
internal-node flag, and all local instructions below the outgoing propagator. -/
abbrev Row := List ℕ × ℕ × Bool × Component × Bool × List Args
def leaves (a : Row) := a.1
def low (a : Row) := a.2.1
def ordered (a : Row) := a.2.2.1
def out (a : Row) := a.2.2.2.1
def internal (a : Row) := a.2.2.2.2.1
def body (a : Row) := a.2.2.2.2.2

def flags (n : ℕ) (labels : List ℕ) : Mask := (List.range n).map (fun i => decide (i∈labels))
def O : Component := (0,0)
def job (p : Momenta) (s t : Mask) (i a j : ℕ) (o l r k : Component) (z : ℕ) : Args :=
  (p,s,t,(i,a,j),(((o,l),r),k),z)
def core (q : Context) (a : Row) (amputated : Bool) : List Args :=
  if internal a then job q.1 (flags q.2.1 (leaves a)) [] 0 0 0 O O O O (if amputated then 1 else 4) :: body a
  else body a

def leaf (q : Context) (i : ℕ) (o : Component) : Row :=
  ([i],i,true,o,false,[job q.1 [] [] i (q.2.2.1.getD i 0) o.2 O O O O
    (if o.1.val=q.2.2.2.getD i 0 then 2 else 0)])

def cubic (q : Context) (a b : Row) (o : Component) : Row :=
  (leaves a++leaves b,min (low a) (low b),ordered a && ordered b && decide (low a<low b),o,true,
    job q.1 (flags q.2.1 (leaves a)) (flags q.2.1 (leaves b)) 0 0 0 o (out a) (out b) O 5 ::
      (core q a false ++ core q b false))

def quartic (q : Context) (a b c : Row) (o : Component) : Row :=
  (leaves a++leaves b++leaves c,min (min (low a) (low b)) (low c),
    ordered a && ordered b && ordered c && decide (low a<low b) && decide (low b<low c),o,true,
    job q.1 [] [] 0 0 0 o (out a) (out b) (out c) 6 :: (core q a false ++ core q b false ++ core q c false))

def summary {n : ℕ} (q : Context) : (t : TreeAmplitudeModel.Tree n) → Component → Assignment t → Row
  | .leaf i,o,_ => leaf q i.val o
  | .cubic t u,o,(i,j,s,z) => cubic q (summary q t i s) (summary q u j z) o
  | .quartic t u v,o,(i,j,k,s,z,w) => quartic q (summary q t i s) (summary q u j z) (summary q v k w) o

theorem header {n : ℕ} (q : Context) (t : TreeAmplitudeModel.Tree n) (o : Component) (s : Assignment t) :
    let a := summary q t o s
    leaves a=t.leaves.map Fin.val ∧ low a=t.minimum ∧ ordered a=DiagramCounter.ordered t ∧ out a=o := by
  induction t generalizing o with
  | leaf i => exact ⟨rfl,rfl,rfl,rfl⟩
  | cubic t u ht hu =>
    obtain ⟨i,j,s,z⟩ := s
    obtain ⟨hl,hm,hc,ho⟩ := ht i s
    obtain ⟨hl',hm',hc',ho'⟩ := hu j z
    exact ⟨by change leaves _ ++ leaves _ = (t.leaves++u.leaves).map Fin.val; rw [hl,hl',List.map_append],
      congrArg₂ min hm hm',by simp only [summary,cubic,ordered,DiagramCounter.ordered] at *; rw [hc,hc',hm,hm'],rfl⟩
  | quartic t u v ht hu hv =>
    obtain ⟨i,j,k,s,z,w⟩ := s
    obtain ⟨hl,hm,hc,ho⟩ := ht i s
    obtain ⟨hl',hm',hc',ho'⟩ := hu j z
    obtain ⟨hl'',hm'',hc'',ho''⟩ := hv k w
    refine ⟨?_,congrArg₂ min (congrArg₂ min hm hm') hm'',?_,rfl⟩
    · change (leaves _++leaves _++leaves _) = (t.leaves++u.leaves++v.leaves).map Fin.val
      rw [hl,hl',hl'',List.map_append,List.map_append]
    · change (_ && _ && _ && _ && _) = (_ && _ && _ && _ && _)
      rw [hc,hc',hc'',hm,hm',hm'']

theorem flags_of_tree {n} (t : TreeAmplitudeModel.Tree n) :
    flags n (t.leaves.map Fin.val)=mask t.leaves.toFinset := by
  unfold flags mask
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,List.mem_toFinset]
    congr 1
    apply propext; rw [List.mem_map]; constructor
    · rintro ⟨j,hj,h⟩
      exact (show j=⟨i,by simpa using hi⟩ from Fin.ext h) ▸ hj
    · intro h
      exact ⟨_,h,rfl⟩

theorem core_correct {n : ℕ} (p : Momenta) (h : Fin n → Fin 2) (c : Fin n → ColorIndex)
    (t : TreeAmplitudeModel.Tree n) (o : Component) (s : Assignment t) (a : Bool) :
    (core (context p h c) (summary (context p h c) t o s) a).map evaluate=PhysicalScalarFactors.factors p h c t a o s := by
  let q := context p h c
  have flag (t : TreeAmplitudeModel.Tree n) (i : Component) (s : Assignment t) :
      flags n (leaves (summary q t i s))=mask t.leaves.toFinset := by rw [(header ..).1,flags_of_tree]
  have prop (t : TreeAmplitudeModel.Tree n) (v : Bool) :
      evaluate (job p (mask t.leaves.toFinset) [] 0 0 0 O O O O (if v then 1 else 4))=PhysicalScalarFactors.prop p t v := by
    cases v <;> rfl
  have cub (t u : TreeAmplitudeModel.Tree n) (o i j : Component) :
      evaluate (job p (mask t.leaves.toFinset) (mask u.leaves.toFinset) 0 0 0 o i j O 5)=PhysicalScalarFactors.link p t u o i j := rfl
  have quart (o i j k : Component) : evaluate (job p [] [] 0 0 0 o i j k 6)=fromPair (BinaryVertexWeights.quarticPair o i j k) := rfl
  change (core q (summary q t o s) a).map evaluate=_
  induction t generalizing o a with
  | leaf i =>
    simp only [summary,core,leaf,internal,body,q,context,List.getD_ofFn_of_lt _ i.isLt,List.map_cons,List.map_nil,
      PhysicalScalarFactors.factors]
    by_cases he : o.1=c i
    · simp only [he,ite_true]; rfl
    · simp only [show o.1.val≠(c i).val from fun he' => he (Fin.ext he'),he,if_false]; rfl
  | cubic t u ht hu =>
    obtain ⟨i,j,s,z⟩ := s
    let bt := summary q t i s
    let bu := summary q u j z
    have hhead := header q (.cubic t u) o (i,j,s,z)
    change evaluate (job p (flags n (leaves (summary q (.cubic t u) o (i,j,s,z)))) [] 0 0 0 O O O O (if a then 1 else 4)) ::
      evaluate (job p (flags n (leaves bt)) (flags n (leaves bu)) 0 0 0 o (out bt) (out bu) O 5) ::
        (core q bt false++core q bu false).map evaluate=_
    dsimp only [bt,bu]; rw [flag (.cubic t u) o (i,j,s,z),flag t i s,flag u j z,(header q t i s).2.2.2,(header q u j z).2.2.2,prop,cub,List.map_append,ht,hu]
    rfl
  | quartic t u v ht hu hv =>
    obtain ⟨i,j,k,s,z,w⟩ := s
    let bt := summary q t i s
    let bu := summary q u j z
    let bv := summary q v k w
    change evaluate (job p (flags n (leaves (summary q (.quartic t u v) o (i,j,k,s,z,w)))) [] 0 0 0 O O O O (if a then 1 else 4)) ::
      evaluate (job p [] [] 0 0 0 o (out bt) (out bu) (out bv) 6) ::
        (core q bt false++core q bu false++core q bv false).map evaluate=_
    dsimp only [bt,bu,bv]; rw [flag (.quartic t u v) o (i,j,k,s,z,w),(header q t i s).2.2.2,(header q u j z).2.2.2,(header q v k w).2.2.2,prop,quart,
      List.map_append,List.map_append,ht,hu,hv]
    rfl

end Color.DecoratedFactorStack
