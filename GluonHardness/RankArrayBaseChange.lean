import GluonHardness.RankArrayProgram

/-! Evaluation of the field-operation program commutes with any homomorphism
of coefficient rings. This allows complex wavefunctions to be compared with
the real current theorem by a polynomial identity. -/
namespace Color.RankArrayBaseChange
open ColoredTransformTable ColoredArrayConvolution RankArrayProgram VertexArrayProgram SeparableTreeVertices
variable {R S : Type} [CommRing R] [CommRing S] {q m : ℕ}

def Maps (f : R →+* S) (a : Table R q m) (b : Table S q m) := ∀ x,f (read m a x)=read m b x

theorem map_conv (f : R →+* S) {a b : Table R q m} {t u : Table S q m}
    (ha : Maps f a t) (hb : Maps f b u) : Maps f (convolution a b).result (convolution t u).result := by
  intro x
  unfold Maps at ha hb
  simp only [convolution_correct,map_sum,map_mul,ha,hb]

private theorem sum_sigma (f : R →+* S) (a : Component → ArrayRun R q m)
    (b : Component → ArrayRun S q m) (h : ∀ i,Maps f (a i).result (b i).result) :
    Maps f (sigma a).result (sigma b).result := by
  intro x
  simp only [read_sigma,map_sum]
  exact Finset.sum_congr rfl (fun i _ => h i x)

private theorem point_add (f : R →+* S) {a b : ArrayRun R q m} {t u : ArrayRun S q m}
    (ha : Maps f a.result t.result) (hb : Maps f b.result u.result) :
    Maps f (point (·+·) a b).result (point (·+·) t u).result := by
  intro x; simp only [read_point,map_add,ha x,hb x]

private theorem point_mul (f : R →+* S) {a b : ArrayRun R q m} {t u : ArrayRun S q m}
    (ha : Maps f a.result t.result) (hb : Maps f b.result u.result) :
    Maps f (point (·*·) a b).result (point (·*·) t u).result := by
  intro x; simp only [read_point,map_mul,ha x,hb x]

structure Related (f : R →+* S) (d : Data R q m) (e : Data S q m) : Prop where
  left : ∀ o i j,Maps f (d.weights.left o i j) (e.weights.left o i j)
  right : ∀ o i j,Maps f (d.weights.right o i j) (e.weights.right o i j)
  four : ∀ o i j k,Maps f (d.weights.four o i j k) (e.weights.four o i j k)
  half : f d.half=e.half
  sixth : f d.sixth=e.sixth
  prop : Maps f d.propagator e.propagator
  leaf : ∀ i,Maps f (get d.singleton i) (get e.singleton i)

theorem numerator_map (f : R →+* S) {d : Data R q m} {e : Data S q m} (h : Related f d e)
    {J : Bank (Table R q m)} {K : Bank (Table S q m)} (hc : ∀ i,Maps f (get J i) (get K i)) (o : Component) :
    Maps f (numerator d J o).result (numerator e K o).result := by
  have cst {r : R} {s : S} (he : f r=s) : Maps (q:=q) (m:=m) f (constant r).result (constant s).result := by
    intro x; simpa only [constant,input,read_tabulate] using he
  apply point_add f
  · apply point_mul f (cst h.half)
    apply sum_sigma f; intro i
    apply sum_sigma f; intro j
    apply point_add f
    · exact map_conv f (point_mul (a:=input _) (b:=input _) (t:=input _) (u:=input _) f (h.left o i j) (hc i)) (hc j)
    · exact map_conv f (hc i) (point_mul (a:=input _) (b:=input _) (t:=input _) (u:=input _) f (h.right o i j) (hc j))
  · apply point_mul f (cst h.sixth)
    apply sum_sigma f; intro i; apply sum_sigma f; intro j; apply sum_sigma f; intro k
    apply point_mul f (h.four o i j k)
    exact map_conv f (map_conv f (hc i) (hc j)) (hc k)

theorem iterate_map (f : R →+* S) {d : Data R q m} {e : Data S q m} (h : Related f d e) (t : ℕ)
    (o : Component) : Maps f (get (iterate d t).result o) (get (iterate e t).result o) := by
  induction t generalizing o with
  | zero => exact h.leaf o
  | succ t ih =>
    intro x
    simp only [iterate,get_result,update,read_tabulate]
    split
    · simp only [read_point,map_mul]
      exact congrArg₂ (·*·) (h.prop x) (numerator_map f h ih o x)
    · exact ih o x

theorem amputate_map (f : R →+* S) {d : Data R q m} {e : Data S q m} (h : Related f d e)
    (t : ℕ) (o : Component) : Maps f (get (amputate d t).result o) (get (amputate e t).result o) := by
  simp only [amputate,get_result]
  exact numerator_map f h (iterate_map f h t) o

end Color.RankArrayBaseChange
