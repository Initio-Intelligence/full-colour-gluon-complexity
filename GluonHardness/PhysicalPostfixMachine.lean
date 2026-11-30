import GluonHardness.DecoratedFactorStack

namespace Color.PhysicalPostfixMachine
open FourGluonSeed TreeAmplitudeModel TreeScalarMonomials SeparableTreeVertices DecoratedDiagramWord
open DecoratedFactorStack BinaryScatteringPreparation ScalarFactorMachine InclusiveScalarMonomials

abbrev Symbol := ℕ × Component
abbrev State := Bool × List Row
def symbol {n} (x : Letter n) : Symbol :=
  (match x.1 with | .inl i => i.val | .inr false => n | .inr true => n+1,x.2)
def dead : State := (false,[])
def zeroRow : Row := ([],0,false,O,false,[])

def advance (q : Context) (st : State) (x : Symbol) : State :=
  let l := st.2
  let top := l.getD 0 zeroRow
  let second := l.getD 1 zeroRow
  let third := l.getD 2 zeroRow
  if !st.1 then dead else
  if x.1<q.2.1 then (true,leaf q x.1 x.2 :: l)
  else if x.1=q.2.1 ∧ 2≤l.length then (true,cubic q second top x.2 :: l.drop 2)
  else if x.1=q.2.1+1 ∧ 3≤l.length then (true,quartic q third second top x.2 :: l.drop 3)
  else dead

def row {n} (q : Context) (b : Branch n) := summary q b.tree b.out b.assignment
def state {n} (q : Context) : Option (List (Branch n)) → State
  | none => dead
  | some l => (true,l.map (row q))

theorem advance_spec {n} (q : Context) (hq : q.2.1=n) (z : Option (List (Branch n))) (x : Letter n) :
    advance q (state q z) (symbol x)=state q (step z x) := by
  cases z with
  | none => rfl
  | some l =>
    rcases x with ⟨i|b,o⟩
    · simp [advance,state,symbol,step,push,row,summary,hq,i.isLt]
    · cases b
      · cases l with
        | nil => simp [advance,symbol,state,step,push,hq,dead]
        | cons v l => cases l with
          | nil => simp [advance,symbol,state,step,push,hq,dead]
          | cons u l => simp [advance,symbol,state,step,push,hq,row,summary,List.getD]
      · cases l with
        | nil => simp [advance,symbol,state,step,push,hq,dead]
        | cons v l => cases l with
          | nil => simp [advance,symbol,state,step,push,hq,dead]
          | cons u l => cases l with
            | nil => simp [advance,symbol,state,step,push,hq,dead]
            | cons t l => simp [advance,symbol,state,step,push,hq,row,summary,List.getD]

theorem run_spec {n} (q : Context) (hq : q.2.1=n) (w : List (Letter n)) (z : Option (List (Branch n))) :
    (w.map symbol).foldl (advance q) (state q z)=state q (w.foldl step z) := by
  induction w generalizing z with
  | nil => rfl
  | cons x w ih => simp only [List.map_cons,List.foldl_cons,advance_spec q hq,ih]

def required (n r : ℕ) := (List.range n).map (fun i => decide (i≠r))
def eligible (q : Context) (r : ℕ) (a : Row) :=
  ordered a && decide (leaves a).Nodup && decide (flags q.2.1 (leaves a)=required q.2.1 r) &&
    decide ((out a).1.val=q.2.2.2.getD r 0)

theorem required_eq {n} (r : Fin n) : required n r.val=mask (Finset.univ.erase r) := by
  apply List.ext_getElem
  · simp [required,mask]
  · intro i hi hj
    simp only [required,List.getElem_map,List.getElem_range,mask,List.getElem_ofFn,Finset.mem_erase,
      Finset.mem_univ,and_true]
    congr 1; apply propext; simp [Fin.ext_iff]

theorem mask_injective {n : ℕ} : Function.Injective (@mask n) := by
  intro s t h
  have hh := List.ofFn_injective h
  ext i
  have hi : decide (i∈s)=decide (i∈t) := congrFun hh i
  simpa only [decide_eq_decide] using hi

theorem eligible_eq {n} (p : Momenta) (h : Fin n → Fin 2) (c : Fin n → ColorIndex) (r : Fin n) (b : Branch n) :
    eligible (context p h c) r (row (context p h c) b)=DecoratedDiagramDecoder.acceptable r c b := by
  let q := context p h c
  obtain ⟨hl,_,ho,hout⟩ := header q b.tree b.out b.assignment
  change eligible q r (row q b)=_
  unfold eligible DecoratedDiagramDecoder.acceptable row
  rw [hl,ho,hout]
  simp only [q,context,List.getD_ofFn_of_lt _ r.isLt,flags_of_tree,required_eq,
    (List.nodup_map_iff Fin.val_injective),mask_injective.eq_iff,Fin.ext_iff]

def finish (q : Context) (r : ℕ) (st : State) : Option (List Args) :=
  let a := st.2.getD 0 zeroRow
  if st.1 && decide (st.2.length=1) && eligible q r a then
    some (job q.1 [] [] r (q.2.2.1.getD r 0) (out a).2 O O O O (if (out a).2=0 then 2 else 3) :: core q a true)
  else none

def program (q : Context) (r : ℕ) (w : List Symbol) := finish q r (w.foldl (advance q) (true,[]))

theorem correct {n} (p : Momenta) (h : Fin n → Fin 2) (c : Fin n → ColorIndex) (r : Fin n) (w : List (Letter n)) :
    (program (context p h c) r (w.map symbol)).map (List.map evaluate)=
      (DecoratedDiagramDecoder.extract r c w).map (PhysicalScalarFactors.single p h c r) := by
  let q := context p h c
  change (finish q r ((w.map symbol).foldl (advance q) (state q (some ([] : List (Branch n)))))).map _=_
  rw [run_spec (n:=n) q rfl w (some [])]
  unfold DecoratedDiagramDecoder.extract
  cases hh : w.foldl step (some []) with
  | none => rfl
  | some l =>
    cases l with
    | nil => rfl
    | cons b rest =>
      cases rest with
      | cons u l => simp [finish,state]
      | nil =>
        have hel : eligible q r (row q b)=_ := eligible_eq p h c r b
        by_cases hb : DecoratedDiagramDecoder.acceptable r c b=true
        · have ha := (DecoratedDiagramDecoder.acceptable_iff r c b).mp hb
          have hout := (header q b.tree b.out b.assignment).2.2.2
          simp only [finish,state,List.map_cons,List.map_nil,List.length_cons,List.length_nil,List.getD,
            List.getElem?_cons_zero,Option.getD_some,decide_true,Bool.true_and,hel,hb,ite_true,dif_pos,Option.map_some,
            List.map_cons]
          apply congrArg some
          change _ = PhysicalScalarFactors.rootEntry p h r b.out.2 :: PhysicalScalarFactors.factors p h c b.tree true (c r,b.out.2) b.assignment
          rw [←ha.2,Prod.eta]
          congr 1
          · change evaluate (job p [] [] r _ (out (summary q b.tree b.out b.assignment)).2 O O O O (if (out (summary q b.tree b.out b.assignment)).2=0 then 2 else 3))=_
            rw [hout]
            simp only [q,context,List.getElem?_ofFn,r.isLt,dif_pos,Option.getD_some,PhysicalScalarFactors.rootEntry]
            by_cases hz : b.out.2=0 <;> simp only [hz,ite_true,ite_false] <;> rfl
          · exact core_correct p h c b.tree b.out b.assignment true
        · simp [finish,state,q,eligible_eq,hb,List.getD]

end Color.PhysicalPostfixMachine
