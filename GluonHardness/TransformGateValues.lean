import GluonHardness.TransformGateBounds

/-! Erasing the gate annotations gives exactly the same scalar table as evaluating
on reals. This holds at every product prefix and before every rank is discarded. -/
noncomputable section
namespace TransformGateValues
open ColoredTransformTable ColoredArrayConvolution TransformGateBounds
variable {q m : ℕ}

def Matches (w : Table Wire q m) (v : Table ℝ q m) :=
  ∀ x,(read m w x).value = read m v x

def annotate (a : Table ℝ q m) := tabulate q m fun x => literal (read m a x)
theorem literal_matches (a : Table ℝ q m) : Matches (annotate a) a := by
  intro x
  simp [annotate,literal]

private theorem parts {w : Table Wire q (m+1)} {a : Table ℝ q (m+1)} (h : Matches w a) :
    Matches w.1 a.1 ∧ ∀ i, Matches (w.2.get i) (a.2.get i) := by
  constructor
  · intro x; simpa [ColoredTransformTable.read] using h (Fin.cons none x)
  · intro i x; simpa [ColoredTransformTable.read] using h (Fin.cons (some i) x)

private theorem combine {w : Table Wire q (m+1)} {a : Table ℝ q (m+1)}
    (hz : Matches w.1 a.1) (hh : ∀ i,Matches (w.2.get i) (a.2.get i)) : Matches w a := by
  intro x
  obtain ⟨⟨b,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (m+1) => Option (Fin q))).surjective x
  change (read (m+1) w (Fin.cons b y)).value=read (m+1) a (Fin.cons b y)
  cases b with
  | none => simpa [ColoredTransformTable.read] using hz y
  | some i => simpa [ColoredTransformTable.read] using hh i y

theorem zip_matches {w t : Table Wire q m} {a b : Table ℝ q m}
    (hw : Matches w a) (ht : Matches t b) (f : ℝ → ℝ → ℝ) :
    Matches (zip (gate f) m w t).result (zip f m a b).result := by
  intro x
  simp only [read_zip,gate,hw x,ht x]

theorem zeta_matches (m : ℕ) (w : Table Wire q m) (a : Table ℝ q m) (h : Matches w a) :
    Matches (zeta m w).result (zeta m a).result := by
  induction m with
  | zero => exact h
  | succ m ih =>
    obtain ⟨hz,hh⟩ := parts h
    apply combine (ih _ _ hz)
    intro i
    rw [zbranch,zbranch]
    exact zip_matches (ih _ _ (hh i)) (ih _ _ hz) (·+·)

theorem inverse_matches (m : ℕ) (w : Table Wire q m) (a : Table ℝ q m) (h : Matches w a) :
    Matches (invert m w).result (invert m a).result := by
  induction m with
  | zero => exact h
  | succ m ih =>
    obtain ⟨hz,hh⟩ := parts h
    apply combine (ih _ _ hz)
    intro i
    rw [ibranch,ibranch]
    exact ih _ _ (zip_matches (hh i) hz (·-·))

@[local simp] private theorem get_eq {A : Type} {n : ℕ} (v : Vector A n) (i : Fin n) :
    v.get i = v[i.val] := rfl

theorem ranks_match {w : Table Wire q m} {a : Table ℝ q m} (h : Matches w a) (k : Fin (m+1)) :
    Matches ((ranks w).get k).result ((ranks a).get k).result := by
  simp only [ranks,get_eq,Vector.getElem_ofFn]
  apply zeta_matches
  intro x
  simp only [read_tabulate]
  split <;> first | exact h x | rfl

theorem products_match (w t : RankedTables Wire q m) (a b : RankedTables ℝ q m)
    (hw : ∀ i,Matches (w.get i).result (a.get i).result)
    (ht : ∀ i,Matches (t.get i).result (b.get i).result) (k n : ℕ) :
    Matches (products w t k n).result (products a b k n).result := by
  induction n with
  | zero =>
    intro x
    simp [products]
    rfl
  | succ n ih => exact zip_matches ih (zip_matches (hw _) (ht _) (·*·)) (·+·)

theorem unrank_match {w t : Table Wire q m} {a b : Table ℝ q m}
    (hw : Matches w a) (ht : Matches t b) (k : Fin (m+1)) :
    Matches (unrank (ranks w) (ranks t) k).result (unrank (ranks a) (ranks b) k).result :=
  inverse_matches _ _ _ (products_match _ _ _ _ (ranks_match hw) (ranks_match ht) _ _)

theorem convolution_matches {w t : Table Wire q m} {a b : Table ℝ q m}
    (hw : Matches w a) (ht : Matches t b) : Matches (convolution w t).result (convolution a b).result := by
  intro x
  simp only [convolution,read_tabulate,get_eq,Vector.getElem_ofFn]
  exact unrank_match hw ht _ x

end TransformGateValues
