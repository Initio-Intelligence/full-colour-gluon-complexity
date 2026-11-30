import GluonHardness.RankNumeratorCode
import GluonHardness.InclusiveArrayAmplitude

namespace Color.RankTableStack
open ColoredTransformTable ColoredArrayConvolution ColoredRankedConvolution SeparableTreeVertices
open RankArrayProgram VertexArrayProgram
variable {R : Type} [Zero R] [Add R] [Sub R] [Mul R] {q m : ℕ}

def entry (env : Input → Table R q m) (t : Term) : Table R q m :=
  (run env (compile t) []).headD (env .zero)

@[simp] theorem entry_exact (env : Input → Table R q m) (t : Term) : entry env t=eval env t := by
  rw [entry,compile_correct]; rfl

def components : List Component :=
  (List.finRange 8).flatMap fun a => (List.finRange 4).map fun u => (a,u)

theorem all_components (o : Component) : o ∈ components := by
  obtain ⟨a,u⟩ := o
  exact List.mem_flatMap.mpr ⟨a,List.mem_finRange _,List.mem_map.mpr ⟨u,List.mem_finRange _,rfl⟩⟩

def setTable (b : Bank (Table R q m)) (o : Component) (a : Table R q m) : Bank (Table R q m) :=
  make fun i => if i=o then a else get b i

def fillBank (f : Component → Table R q m) (l : List Component) (b : Bank (Table R q m)) :=
  l.foldl (fun dest o => setTable dest o (f o)) b

theorem filled (f : Component → Table R q m) (l : List Component) (b : Bank (Table R q m)) (o : Component) :
    get (fillBank f l b) o=if o∈l then f o else get b o := by
  induction l generalizing b with
  | nil => simp [fillBank]
  | cons a l ih =>
    change get (fillBank f l (setTable b a (f a))) o=_
    rw [ih]; simp only [setTable,get_make,List.mem_cons]; split_ifs <;> tauto

def pass (d : Data R q m) (old : Bank (Table R q m)) (terms : Component → Term) :=
  fillBank (fun o => entry (load d old) (terms o)) components old

theorem pass_read (d : Data R q m) (old : Bank (Table R q m)) (terms : Component → Term) (o) :
    get (pass d old terms) o=eval (load d old) (terms o) := by
  simp [pass,filled,all_components]

theorem bank_ext {A : Type} {a b : Bank A} (h : ∀ o,get a o=get b o) : a=b := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  exact h (⟨i,hi⟩,⟨j,hj⟩)

def rankLoop (d : Data R q m) : ℕ → Bank (Table R q m)
  | 0 => d.singleton
  | t+1 => pass d (rankLoop d t) (fun o => updateTerm o (t+2))

theorem loop_exact (d : Data R q m) (t : ℕ) : rankLoop d t=(iterate d t).result := by
  induction t with
  | zero => rfl
  | succ t ih =>
    apply bank_ext; intro o
    rw [rankLoop,ih,pass_read,update_term]
    simp only [iterate,materialize,get_make]

def rootBank (d : Data R q m) (t : ℕ) := pass d (rankLoop d t) numeratorTerm

theorem root_bank (d : Data R q m) (t : ℕ) : rootBank d t=(amputate d t).result := by
  apply bank_ext; intro o
  rw [rootBank,loop_exact,pass_read,numerator_term]
  simp only [amputate,materialize,get_make]

def passWork (q m : ℕ) (terms : Component → Term) :=
  (components.map (fun o => ((compile (terms o)).map (stepWork q m)).sum)).sum

theorem bank_work {terms : Component → Term} (hs : ∀ o,(compile (terms o)).length≤stageLimit) :
    passWork q m terms ≤ 32*stageLimit*(12*(m+1)^2*(q+1)^m) := by
  have h (l : List Component) :
      (l.map (fun o => ((compile (terms o)).map (stepWork q m)).sum)).sum ≤
        l.length*(stageLimit*(12*(m+1)^2*(q+1)^m)) := by
    induction l with
    | nil => simp
    | cons o l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      have ho := (work (q:=q) (m:=m) (compile (terms o))).trans (Nat.mul_le_mul_right _ (hs o))
      exact (Nat.add_le_add ho ih).trans_eq (by ring)
  simpa only [passWork,show components.length=32 by decide,Nat.mul_assoc] using h components

def totalWork (q m t : ℕ) := passWork q m numeratorTerm +
  ((List.range t).map (fun j => passWork q m (fun o => updateTerm o (j+2)))).sum

private theorem stage_sum (C a : ℕ) (f : ℕ → ℕ) (ha : a≤C) (hf : ∀ j,f j≤C) (t : ℕ) :
    a+((List.range t).map f).sum ≤ (t+1)*C := by
  induction t with
  | zero => simpa using ha
  | succ t ih =>
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,
      List.sum_cons,List.sum_nil,Nat.add_zero,←Nat.add_assoc,Nat.succ_mul (t+1)]
    exact Nat.add_le_add ih (hf t)

theorem total_work (q m t : ℕ) :
    totalWork q m t ≤ (t+1)*(32*stageLimit*(12*(m+1)^2*(q+1)^m)) :=
  stage_sum _ _ _ (bank_work (terms:=numeratorTerm) (fun o => (Nat.le_add_right _ 8).trans (numerator_size o)))
    (fun j => bank_work (fun o => update_size o (j+2))) t

/-- Three dense component banks allow the old bank, the destination bank and a
fresh copy during an overwrite. Each prepared coefficient table is counted
even when its contents happen to be constant. -/
def residentTables := 3*32 + 32 + 1 + 2*32^3 + 32^4

theorem pass_storage (d : Data R q m) (old : Bank (Table R q m)) {terms : Component → Term}
    (hs : ∀ o,(compile (terms o)).length≤stageLimit) (o : Component) (a b : List Cmd)
    (he : compile (terms o)=a++b) :
    residentTables*(q+1)^m + 2 + ((run (load d old) a []).length+1)*(q+1)^m +
      ColoredTableMachine.capacity q m ≤ (residentTables+stageLimit+12)*(m+1)*(q+1)^m := by
  have hl := live (load d old) a b
  rw [←he] at hl
  have h := hs o
  have hn : 1≤(q+1)^m := Nat.one_le_pow _ _ (by omega)
  have h₁ : ((compile (terms o)).length+10)*(m+1)*(q+1)^m ≤ (stageLimit+10)*(m+1)*(q+1)^m := by gcongr
  have h₂ : residentTables*(q+1)^m+2 ≤ (residentTables+2)*(m+1)*(q+1)^m := by
    calc
      _ ≤ (residentTables+2)*(q+1)^m := by rw [Nat.add_mul]; omega
      _ ≤ _ := by gcongr; exact Nat.le_mul_of_pos_right _ (by omega)
  calc
    _ ≤ (residentTables+2)*(m+1)*(q+1)^m+(stageLimit+10)*(m+1)*(q+1)^m := by
      rw [Nat.add_assoc]; exact Nat.add_le_add h₂ (hl.trans h₁)
    _ = _ := by ring

end Color.RankTableStack
