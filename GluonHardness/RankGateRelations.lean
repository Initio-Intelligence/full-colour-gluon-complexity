import GluonHardness.RankArrayProgram
import GluonHardness.TransformGateBounds

/-! Relations preserved by the four scalar operations are preserved by the
entire ranked evaluator, including the temporary ranks and the final mask. -/
namespace Color.RankGateRelations
open ColoredTransformTable ColoredArrayConvolution SeparableTreeVertices RankArrayProgram VertexArrayProgram
variable {A B : Type} [Zero A] [Add A] [Mul A] [Sub A] [Zero B] [Add B] [Mul B] [Sub B]
variable {q m : ℕ}

structure Compatible (r : A → B → Prop) : Prop where
  zero : r 0 0
  add : ∀ {a b c d},r a b → r c d → r (a+c) (b+d)
  mul : ∀ {a b c d},r a b → r c d → r (a*c) (b*d)
  sub : ∀ {a b c d},r a b → r c d → r (a-c) (b-d)

variable {r : A → B → Prop} (h : Compatible r)
def Tables (r : A → B → Prop) (a : Table A q m) (b : Table B q m) :=
  ∀ x,r (read m a x) (read m b x)

private theorem parts {a : Table A q (m+1)} {b : Table B q (m+1)} (hr : Tables r a b) :
    Tables r a.1 b.1 ∧ ∀ i,Tables r (a.2.get i) (b.2.get i) := by
  constructor
  · intro x; simpa [ColoredTransformTable.read] using hr (Fin.cons none x)
  · intro i x; simpa [ColoredTransformTable.read] using hr (Fin.cons (some i) x)

private theorem combine {a : Table A q (m+1)} {b : Table B q (m+1)}
    (hz : Tables r a.1 b.1) (hh : ∀ i,Tables r (a.2.get i) (b.2.get i)) : Tables r a b := by
  intro x; obtain ⟨⟨i,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (m+1) => Option (Fin q))).surjective x
  change r (ColoredTransformTable.read (m+1) a (Fin.cons i y)) (ColoredTransformTable.read (m+1) b (Fin.cons i y))
  cases i with
  | none => simpa [ColoredTransformTable.read] using hz y
  | some i => simpa [ColoredTransformTable.read] using hh i y

theorem zipped {a c : Table A q m} {b d : Table B q m} (ha : Tables r a b) (hc : Tables r c d)
    (f : A → A → A) (g : B → B → B) (hf : ∀ {a b c d}, r a b → r c d → r (f a c) (g b d)) :
    Tables r (zip f m a c).result (zip g m b d).result := by
  intro x; simp only [read_zip]; exact hf (ha x) (hc x)

include h

theorem zeta_rel (m : ℕ) (a : Table A q m) (b : Table B q m) (hr : Tables r a b) :
    Tables r (zeta m a).result (zeta m b).result := by
  induction m with
  | zero => exact hr
  | succ m ih =>
    obtain ⟨hz,hh⟩ := parts hr
    apply combine (r:=r) (a:=(zeta _ a).result) (b:=(zeta _ b).result) (ih _ _ hz)
    intro i; rw [TransformGateBounds.zbranch,TransformGateBounds.zbranch]
    exact zipped (ih _ _ (hh i)) (ih _ _ hz) (·+·) (·+·) h.add

theorem invert_rel (m : ℕ) (a : Table A q m) (b : Table B q m) (hr : Tables r a b) :
    Tables r (invert m a).result (invert m b).result := by
  induction m with
  | zero => exact hr
  | succ m ih =>
    obtain ⟨hz,hh⟩ := parts hr
    apply combine (r:=r) (a:=(invert _ a).result) (b:=(invert _ b).result) (ih _ _ hz)
    intro i; rw [TransformGateBounds.ibranch,TransformGateBounds.ibranch]
    exact ih _ _ (zipped (hh i) hz (·-·) (·-·) h.sub)

omit h in
@[local simp] private theorem get_eq {C : Type} {n : ℕ} (v : Vector C n) (i : Fin n) :
    v.get i=v[i.val] := rfl

theorem rank_rel {a : Table A q m} {b : Table B q m} (hr : Tables r a b) (k : Fin (m+1)) :
    Tables r ((ranks a).get k).result ((ranks b).get k).result := by
  simp only [ranks,get_eq,Vector.getElem_ofFn]; apply zeta_rel h
  intro x; simp only [read_tabulate]; split <;> first | exact hr x | exact h.zero

theorem product_rel (a c : RankedTables A q m) (b d : RankedTables B q m)
    (ha : ∀ i,Tables r (a.get i).result (b.get i).result)
    (hc : ∀ i,Tables r (c.get i).result (d.get i).result) (k n : ℕ) :
    Tables r (products a c k n).result (products b d k n).result := by
  induction n with
  | zero => intro x; simpa [products] using h.zero
  | succ n ih => exact zipped ih (zipped (ha _) (hc _) (·*·) (·*·) h.mul) (·+·) (·+·) h.add

theorem conv_rel {a c : Table A q m} {b d : Table B q m} (ha : Tables r a b) (hc : Tables r c d) :
    Tables r (convolution a c).result (convolution b d).result := by
  intro x; simp only [convolution,read_tabulate,get_eq,Vector.getElem_ofFn]
  exact invert_rel h _ _ _ (product_rel h _ _ _ _ (rank_rel h ha) (rank_rel h hc) _ _) x

private theorem sumRel {I : Type} (l : List I) (f : I → ArrayRun A q m) (g : I → ArrayRun B q m)
    (hf : ∀ i,Tables r (f i).result (g i).result) :
    Tables r (addAll (l.map f)).result (addAll (l.map g)).result := by
  induction l with
  | nil => intro x; simpa [addAll,input] using h.zero
  | cons i l ih => exact zipped (hf i) ih (·+·) (·+·) h.add

theorem sigma_rel (f : Component → ArrayRun A q m) (g : Component → ArrayRun B q m)
    (hf : ∀ i,Tables r (f i).result (g i).result) : Tables r (sigma f).result (sigma g).result := by
  have fin {n : ℕ} (f : Fin n → ArrayRun A q m) (g : Fin n → ArrayRun B q m)
      (hg : ∀ i,Tables r (f i).result (g i).result) :
      Tables r (addAll (List.ofFn f)).result (addAll (List.ofFn g)).result := by
    simpa only [List.ofFn_eq_map] using sumRel h (List.finRange n) f g hg
  exact fin _ _ (fun i => fin _ _ (fun j => hf (i,j)))

structure Environment (r : A → B → Prop) (a : Data A q m) (b : Data B q m)
    (u : Bank (Table A q m)) (v : Bank (Table B q m)) : Prop where
  current : ∀ i,Tables r (get u i) (get v i)
  left : ∀ o i j,Tables r (a.weights.left o i j) (b.weights.left o i j)
  right : ∀ o i j,Tables r (a.weights.right o i j) (b.weights.right o i j)
  four : ∀ o i j k,Tables r (a.weights.four o i j k) (b.weights.four o i j k)
  half : r a.half b.half
  sixth : r a.sixth b.sixth
  propagator : Tables r a.propagator b.propagator

theorem numerator_rel {a : Data A q m} {b : Data B q m} {u v} (e : Environment r a b u v) (o : Component) :
    Tables r (numerator a u o).result (numerator b v o).result := by
  have constantRel {x y} (hr : r x y) : Tables r (constant (q:=q) (m:=m) x).result (constant y).result := by
    intro z; simpa [constant,input] using hr
  apply zipped (r:=r) (q:=q) (m:=m) _ _ (·+·) (·+·) h.add
  · apply zipped (r:=r) (q:=q) (m:=m) (constantRel e.half) _ (·*·) (·*·) h.mul
    apply sigma_rel h; intro i; apply sigma_rel h; intro j
    apply zipped (r:=r) (q:=q) (m:=m) _ _ (·+·) (·+·) h.add
    · exact conv_rel h (zipped (e.left o i j) (e.current _) (·*·) (·*·) h.mul) (e.current _)
    · exact conv_rel h (e.current _) (zipped (e.right o i j) (e.current _) (·*·) (·*·) h.mul)
  · apply zipped (r:=r) (q:=q) (m:=m) (constantRel e.sixth) _ (·*·) (·*·) h.mul
    apply sigma_rel h; intro i; apply sigma_rel h; intro j; apply sigma_rel h; intro k
    exact zipped (e.four o i j k) (conv_rel h (conv_rel h (e.current _) (e.current _)) (e.current _)) (·*·) (·*·) h.mul

theorem update_rel {a : Data A q m} {b : Data B q m} {u v} (e : Environment r a b u v) (k : ℕ) (o : Component) :
    Tables r (update a k u o).result (update b k v o).result := by
  intro x
  simp only [update,read_tabulate]; split
  · exact zipped e.propagator (numerator_rel h e o) (·*·) (·*·) h.mul x
  · exact e.current o x

end Color.RankGateRelations
