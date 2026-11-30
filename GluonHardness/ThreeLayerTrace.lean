import GluonHardness.EdgeColoredGadget
import GluonHardness.TensorProductAlgebra
import GluonHardness.ColoredMatching
import GluonHardness.ColoredEdgeOrder
import Mathlib.Data.List.NodupEquivFin

/-!
Exact three-layer dipole-word trace identity, proved from the actual finite
matrix definitions and color-ordered cubic incidence. The query specialization
uses the explicit even port permutations of the six-vertex ladder.
-/
noncomputable section
namespace Color.ThreeLayerTrace
open scoped BigOperators
open DipoleWordBounds DepolarizationMixing AdjointColor

/-- True inserts on the left; false inserts on the right, matching the
outermost-first recursive observable convention in wordObservable. -/
def sideMultiply (left : Bool) (T O : LocalMatrix) : LocalMatrix :=
  if left then T * O else O * T

def orientedTriple (a b c : ColorIndex) (l0 l1 l2 : Bool) : LocalMatrix :=
  sideMultiply l0 (adjointMatrix a)
    (sideMultiply l1 (adjointMatrix b) (sideMultiply l2 (adjointMatrix c) 1))

def orientationSign (left : Bool) : ℂ := if left then 1 else -1

/-- All eight actual local left/right patterns depend only on the middle bit. -/
theorem orientedTriple_trace (a b c : ColorIndex) (l0 l1 l2 : Bool) :
    Matrix.trace (orientedTriple a b c l0 l1 l2) =
      orientationSign l1 * (3 * Complex.I / 4) * (interpret (G a b c) : ℂ) := by
  have hrev : interpret (G c b a) = -interpret (G a b c) := by
    rw [real_G_cyclic c b a, real_G_cyclic b a c, real_G_swap_last]
  have hcyc : interpret (G b c a) = interpret (G a b c) := (real_G_cyclic a b c).symm
  have hswap : interpret (G a c b) = -interpret (G a b c) := real_G_swap_last a b c
  cases l0 <;> cases l1 <;> cases l2 <;>
    simp [orientedTriple, sideMultiply, orientationSign, ← Matrix.mul_assoc,
      adjoint_triple_trace, hrev, hcyc, hswap]

theorem orientationSign_opposite (b : Bool) :
    orientationSign b * orientationSign (!b) = -1 := by
  cases b <;> norm_num [orientationSign]

abbrev TermChoice := ColorIndex × Bool

/-- One actual summand of E_ij: the Boolean selects its left endpoint. -/
def orientedDipole {r : ℕ} (i j : Fin r) (t : TermChoice)
    (O : StateMatrix r) : StateMatrix r :=
  if t.2 then localAdjoint i t.1 * O * localAdjoint j t.1
  else localAdjoint j t.1 * O * localAdjoint i t.1

def orientedFactors {r : ℕ} (i j : Fin r) (t : TermChoice)
    (M : Fin r → LocalMatrix) : Fin r → LocalMatrix := fun s =>
  localFactors (if t.2 then i else j) t.1 s * M s *
    localFactors (if t.2 then j else i) t.1 s

theorem dipoleMap_eq_sum {r : ℕ} (i j : Fin r) (O : StateMatrix r) :
    dipoleMap i j O = ∑ t : TermChoice, orientedDipole i j t O := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, orientedDipole, Bool.false_eq_true, if_false, if_true,
    dipoleMap]

theorem orientedDipole_sum {r : ℕ} {α : Type*} [Fintype α]
    (i j : Fin r) (t : TermChoice) (O : α → StateMatrix r) :
    orientedDipole i j t (∑ a, O a) = ∑ a, orientedDipole i j t (O a) := by
  cases h : t.2 <;>
    simp only [orientedDipole, h, Bool.false_eq_true, if_false, if_true,
      Matrix.mul_sum, Matrix.sum_mul]

theorem orientedDipole_tensor {r : ℕ} (i j : Fin r) (t : TermChoice)
    (M : Fin r → LocalMatrix) :
    orientedDipole i j t (tensorProduct M) = tensorProduct (orientedFactors i j t M) := by
  unfold orientedFactors
  cases h : t.2 <;>
    simp only [orientedDipole, h, Bool.false_eq_true, if_false, if_true] <;>
    rw [← tensorProduct_localAdjoint, ← tensorProduct_localAdjoint,
      tensorProduct_mul, tensorProduct_mul]

/-- Expansion term for the actual recursive observable, indexed by one
color and one Boolean orientation per list position. -/
def orientedWord {r : ℕ} : (w : List (Fin r × Fin r)) →
    (Fin w.length → TermChoice) → StateMatrix r
  | [], _ => 1
  | ij :: w, t => orientedDipole ij.1 ij.2 (t ⟨0, by simp⟩)
      (orientedWord w (fun k => t k.succ))

def orientedLocalWord {r : ℕ} : (w : List (Fin r × Fin r)) →
    (Fin w.length → TermChoice) → Fin r → LocalMatrix
  | [], _ => fun _ => 1
  | ij :: w, t => orientedFactors ij.1 ij.2 (t ⟨0, by simp⟩)
      (orientedLocalWord w (fun k => t k.succ))

theorem orientedWord_tensor {r : ℕ} (w : List (Fin r × Fin r))
    (t : Fin w.length → TermChoice) :
    orientedWord w t = tensorProduct (orientedLocalWord w t) := by
  induction w with
  | nil => exact (tensorProduct_one r).symm
  | cons ij w ih =>
      simp only [orientedWord, orientedLocalWord]
      rw [ih, orientedDipole_tensor]

theorem sum_word_choices_succ {n : ℕ} (f : (Fin (n+1) → TermChoice) → StateMatrix r) :
    (∑ t : Fin (n+1) → TermChoice, f t) =
      ∑ x : TermChoice, ∑ t : Fin n → TermChoice, f (Fin.cons x t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => TermChoice)).sum_comp f]
  rw [Fintype.sum_prod_type]
  rfl

/-- Full finite expansion of the actual E-word, proved by its defining recursion. -/
theorem wordObservable_expansion {r : ℕ} (w : List (Fin r × Fin r)) :
    wordObservable w = ∑ t : Fin w.length → TermChoice, orientedWord w t := by
  induction w with
  | nil => simp [wordObservable, orientedWord]
  | cons ij w ih =>
      rw [wordObservable, ih, dipoleMap_eq_sum]
      simp_rw [orientedDipole_sum]
      change _ = ∑ t : Fin (w.length+1) → TermChoice, orientedWord (ij :: w) t
      rw [sum_word_choices_succ (fun t : Fin (w.length+1) → TermChoice => orientedWord (ij :: w) t)]
      rfl

/-- Actual sequential E-word trace equals the orientation/color sum of
products of local traces; neither expansion nor factorization is assumed. -/
theorem word_trace_expansion {r : ℕ} (w : List (Fin r × Fin r)) :
    Matrix.trace (wordObservable w) =
      ∑ t : Fin w.length → TermChoice, ∏ s : Fin r,
        Matrix.trace (orientedLocalWord w t s) := by
  rw [wordObservable_expansion, Matrix.trace_sum]
  simp_rw [orientedWord_tensor, tensorProduct_trace]

/-- A local insertion for a fixed edge/color/orientation choice. -/
def siteStep {r : ℕ} (ij : Fin r × Fin r) (t : TermChoice) (s : Fin r)
    (O : LocalMatrix) : LocalMatrix :=
  localFactors (if t.2 then ij.1 else ij.2) t.1 s * O *
    localFactors (if t.2 then ij.2 else ij.1) t.1 s

def fixedLocalWord {r : ℕ} {α : Type*} (ends : α → Fin r × Fin r)
    (choice : α → TermChoice) (edges : List α) (s : Fin r) : LocalMatrix :=
  edges.foldr (fun edge O => siteStep (ends edge) (choice edge) s O) 1

def positionChoices {r : ℕ} {α : Type*} (ends : α → Fin r × Fin r)
    (choice : α → TermChoice) (edges : List α) :
    Fin (edges.map ends).length → TermChoice :=
  fun k => choice (edges[k.val]'(by simpa using k.isLt))

theorem localWord_positionChoices {r : ℕ} {α : Type*} (ends : α → Fin r × Fin r)
    (choice : α → TermChoice) (edges : List α) :
    orientedLocalWord (edges.map ends) (positionChoices ends choice edges) =
      fixedLocalWord ends choice edges := by
  induction edges with
  | nil => rfl
  | cons edge edges ih =>
      change orientedFactors (ends edge).1 (ends edge).2 (choice edge)
        (orientedLocalWord (edges.map ends) (positionChoices ends choice edges)) = _
      rw [ih]
      rfl

def edgePositionEquiv {r : ℕ} {α : Type*} [DecidableEq α]
    (ends : α → Fin r × Fin r) (edges : List α) (hn : edges.Nodup)
    (hc : ∀ edge : α, edge ∈ edges) : Fin (edges.map ends).length ≃ α :=
  (finCongr (by simp)).trans (List.Nodup.getEquivOfForallMemList edges hn hc)

def positionChoicesEquiv {r : ℕ} {α : Type*} [DecidableEq α]
    (ends : α → Fin r × Fin r) (edges : List α) (hn : edges.Nodup)
    (hc : ∀ edge : α, edge ∈ edges) :
    (α → TermChoice) ≃ (Fin (edges.map ends).length → TermChoice) :=
  Equiv.arrowCongr (edgePositionEquiv ends edges hn hc).symm (Equiv.refl _)

theorem positionChoicesEquiv_apply {r : ℕ} {α : Type*} [DecidableEq α]
    (ends : α → Fin r × Fin r) (edges : List α) (hn : edges.Nodup)
    (hc : ∀ edge : α, edge ∈ edges) (choice : α → TermChoice) :
    positionChoicesEquiv ends edges hn hc choice = positionChoices ends choice edges := by
  rfl

/-- Reindex the actual word expansion by graph edges, when each edge occurs
exactly once. This is proved using an explicit bijection of list positions. -/
theorem word_trace_edge_expansion {r : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (ends : α → Fin r × Fin r) (edges : List α) (hn : edges.Nodup)
    (hc : ∀ edge : α, edge ∈ edges) :
    Matrix.trace (wordObservable (edges.map ends)) =
      ∑ choice : α → TermChoice, ∏ s : Fin r,
        Matrix.trace (fixedLocalWord ends choice edges s) := by
  rw [word_trace_expansion]
  rw [← (positionChoicesEquiv ends edges hn hc).sum_comp (fun t =>
    ∏ s : Fin r, Matrix.trace (orientedLocalWord (edges.map ends) t s))]
  simp_rw [positionChoicesEquiv_apply, localWord_positionChoices]

theorem foldr_filter_of_skip {α β : Type*} (f : α → β → β) (keep : α → Bool)
    (hskip : ∀ a, keep a = false → ∀ b, f a b = b) (initial : β) (l : List α) :
    l.foldr f initial = (l.filter keep).foldr f initial := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      cases h : keep a <;> simp [h, hskip, ih]

#print axioms word_trace_edge_expansion

def endpointLeft (orientation : Bool) (side : Fin 2) : Bool :=
  if side = 0 then orientation else !orientation

def vertexLeft {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (θ : Fin e → Bool) (x : Fin v) (p : Fin 3) : Bool :=
  endpointLeft (θ (g.incidence (x,p)).1) (g.incidence (x,p)).2

theorem colored_endpoint_incidence {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) (hlabel : ∀ x p, label (g.incidence (x,p)).1 = p)
    (j : Fin 3) (edge : ColoredMatching.EdgesOfColor label j) (side : Fin 2) :
    g.incidence ((g.incidence.symm (edge.val,side)).1,j) = (edge.val,side) := by
  let vp := g.incidence.symm (edge.val,side)
  have hi : g.incidence (vp.1,vp.2) = (edge.val,side) := g.incidence.apply_symm_apply _
  have hl := hlabel vp.1 vp.2
  rw [hi] at hl
  have hp : vp.2 = j := hl.symm.trans edge.property
  exact (congrArg (fun p => g.incidence (vp.1,p)) hp).symm.trans hi

/-- Middle-edge endpoint signs cancel to -1 for each actual matching edge. -/
theorem middle_sign_product {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) (hlabel : ∀ x p, label (g.incidence (x,p)).1 = p)
    (θ : Fin e → Bool) :
    (∏ x : Fin v, orientationSign (vertexLeft g θ x 1)) = (-1 : ℂ)^(v/2) := by
  rw [ColoredMatching.product_over_matching g label hlabel 1]
  have ht (edge : ColoredMatching.EdgesOfColor label 1) :
      orientationSign (vertexLeft g θ (g.incidence.symm (edge.val,0)).1 1) *
      orientationSign (vertexLeft g θ (g.incidence.symm (edge.val,1)).1 1) = -1 := by
    have h0 := colored_endpoint_incidence g label hlabel 1 edge 0
    have h1 := colored_endpoint_incidence g label hlabel 1 edge 1
    simpa [vertexLeft, endpointLeft, h0, h1] using orientationSign_opposite (θ edge.val)
  simp_rw [ht]
  simp only [Finset.prod_const, Finset.card_univ]
  congr 1
  have hc := ColoredMatching.matching_cardinality g label hlabel 1
  omega

/-- The complete orientation sum is derived from the matching, not assumed. -/
theorem middle_orientation_sum {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) (hlabel : ∀ x p, label (g.incidence (x,p)).1 = p) :
    (∑ θ : Fin e → Bool, ∏ x : Fin v, orientationSign (vertexLeft g θ x 1)) =
      (2 : ℂ)^e * (-1 : ℂ)^(v/2) := by
  simp_rw [middle_sign_product g label hlabel]
  simp

def edgeEnds {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e) (edge : Fin e) :
    Fin v × Fin v :=
  ((g.incidence.symm (edge,0)).1, (g.incidence.symm (edge,1)).1)

theorem edgeEnds_distinct {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) (hlabel : ∀ x p, label (g.incidence (x,p)).1 = p)
    (edge : Fin e) : (edgeEnds g edge).1 ≠ (edgeEnds g edge).2 := by
  intro h
  let sub : ColoredMatching.EdgesOfColor label (label edge) := ⟨edge,rfl⟩
  let E := ColoredMatching.vertexMatchingEquiv g label hlabel (label edge)
  have h' : E.symm (sub,0) = E.symm (sub,1) := h
  have hs : (0 : Fin 2) = 1 := congrArg Prod.snd (E.symm.injective h')
  exact (by decide : (0 : Fin 2) ≠ 1) hs

theorem siteStep_skip {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (x : Fin v) (edge : Fin e) (hnot : ¬ ColoredEdgeOrder.Incident g x edge)
    (t : TermChoice) (O : LocalMatrix) : siteStep (edgeEnds g edge) t x O = O := by
  have hx (side : Fin 2) : x ≠ (g.incidence.symm (edge,side)).1 := by
    intro heq
    apply hnot
    refine ⟨(g.incidence.symm (edge,side)).2, ?_⟩
    rw [heq]
    exact congrArg Prod.fst (g.incidence.apply_symm_apply (edge,side))
  cases h : t.2 <;> simp [siteStep, edgeEnds, localFactors, h, hx 0, hx 1]

theorem siteStep_endpoint {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) (hlabel : ∀ x p, label (g.incidence (x,p)).1 = p)
    (edge : Fin e) (t : TermChoice) (side : Fin 2) (O : LocalMatrix) :
    siteStep (edgeEnds g edge) t (g.incidence.symm (edge,side)).1 O =
      sideMultiply (endpointLeft t.2 side) (adjointMatrix t.1) O := by
  have hn := edgeEnds_distinct g label hlabel edge
  have hn' := Ne.symm hn
  fin_cases side <;> cases h : t.2 <;>
    simp [siteStep, localFactors, sideMultiply, endpointLeft, edgeEnds] at hn hn' ⊢ <;>
    simp [h, hn, hn']

theorem siteStep_port {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) (hlabel : ∀ x p, label (g.incidence (x,p)).1 = p)
    (χ : Fin e → ColorIndex) (θ : Fin e → Bool) (x : Fin v) (p : Fin 3)
    (O : LocalMatrix) :
    siteStep (edgeEnds g (g.incidence (x,p)).1)
      (χ (g.incidence (x,p)).1, θ (g.incidence (x,p)).1) x O =
    sideMultiply (vertexLeft g θ x p)
      (adjointMatrix (ClosedColorGraph.portColor g χ x p)) O := by
  have h := siteStep_endpoint g label hlabel (g.incidence (x,p)).1
    (χ (g.incidence (x,p)).1, θ (g.incidence (x,p)).1) (g.incidence (x,p)).2 O
  simpa only [Prod.mk.eta, Equiv.symm_apply_apply, vertexLeft, ClosedColorGraph.portColor] using h

/-- For the actual three-layer edge order, the local fold has exactly the
three incident insertions in port order. All other edges act as identities. -/
theorem fixedLocalWord_three_layers {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) (hlabel : ∀ x p, label (g.incidence (x,p)).1 = p)
    (χ : Fin e → ColorIndex) (θ : Fin e → Bool) (x : Fin v) :
    fixedLocalWord (edgeEnds g) (fun edge => (χ edge,θ edge))
      (ColoredEdgeOrder.edgeOrder label) x =
    orientedTriple (ClosedColorGraph.portColor g χ x 0)
      (ClosedColorGraph.portColor g χ x 1) (ClosedColorGraph.portColor g χ x 2)
      (vertexLeft g θ x 0) (vertexLeft g θ x 1) (vertexLeft g θ x 2) := by
  unfold fixedLocalWord
  rw [foldr_filter_of_skip _ (fun edge => decide (ColoredEdgeOrder.Incident g x edge))]
  · rw [ColoredEdgeOrder.edgeOrder_filter_incident g label hlabel x]
    simp only [List.foldr_cons, List.foldr_nil, siteStep_port g label hlabel, orientedTriple]
  · intro edge hkeep O
    exact siteStep_skip g x edge (of_decide_eq_false hkeep) (χ edge,θ edge) O

/-- The concrete sequential word, ordered by labels 0,1,2. -/
def graphWord {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) : List (Fin v × Fin v) :=
  (ColoredEdgeOrder.edgeOrder label).map (edgeEnds g)

theorem graphWord_trace_local_expansion {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) (hlabel : ∀ x p, label (g.incidence (x,p)).1 = p) :
    Matrix.trace (wordObservable (graphWord g label)) =
      ∑ χ : Fin e → ColorIndex, ∑ θ : Fin e → Bool, ∏ x : Fin v,
        orientationSign (vertexLeft g θ x 1) * (3 * Complex.I / 4) *
          (interpret (G (ClosedColorGraph.portColor g χ x 0)
            (ClosedColorGraph.portColor g χ x 1) (ClosedColorGraph.portColor g χ x 2)) : ℂ) := by
  unfold graphWord
  rw [word_trace_edge_expansion (edgeEnds g) (ColoredEdgeOrder.edgeOrder label)
    (ColoredEdgeOrder.edgeOrder_nodup label) (ColoredEdgeOrder.mem_edgeOrder label)]
  rw [← (Equiv.arrowProdEquivProdArrow (Fin e) (fun _ => ColorIndex) (fun _ => Bool)).symm.sum_comp
    (fun choice => ∏ x : Fin v, Matrix.trace
      (fixedLocalWord (edgeEnds g) choice (ColoredEdgeOrder.edgeOrder label) x))]
  rw [Fintype.sum_prod_type]
  simp only [Equiv.arrowProdEquivProdArrow]
  simp_rw [fixedLocalWord_three_layers g label hlabel, orientedTriple_trace]
  rfl

/-- Factoring the proved actual word expansion gives the complex coefficient
before the even-vertex phase cancellation. -/
theorem graphWord_trace_G {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) (hlabel : ∀ x p, label (g.incidence (x,p)).1 = p) :
    Matrix.trace (wordObservable (graphWord g label)) =
      (2 : ℂ)^e * (-1 : ℂ)^(v/2) * (3 * Complex.I / 4)^v *
        (ClosedColorGraph.realEvaluation g : ℂ) := by
  rw [graphWord_trace_local_expansion g label hlabel]
  have hc (χ : Fin e → ColorIndex) :
      (∑ θ : Fin e → Bool, ∏ x : Fin v,
        orientationSign (vertexLeft g θ x 1) * (3 * Complex.I / 4) *
          (interpret (G (ClosedColorGraph.portColor g χ x 0)
            (ClosedColorGraph.portColor g χ x 1) (ClosedColorGraph.portColor g χ x 2)) : ℂ)) =
      (2 : ℂ)^e * (-1 : ℂ)^(v/2) * (3 * Complex.I / 4)^v *
        (ClosedColorGraph.assignmentWeight g χ : ℂ) := by
    simp_rw [Finset.prod_mul_distrib, middle_sign_product g label hlabel]
    simp [ClosedColorGraph.assignmentWeight, Complex.ofReal_prod, mul_assoc, div_pow]
  simp_rw [hc]
  rw [← Finset.mul_sum]
  simp only [ClosedColorGraph.realEvaluation, Complex.ofReal_sum]

/-- The even vertex count and cubic handshaking identity cancel every phase. -/
theorem trace_scalar_coefficient (v e : ℕ) (hv : Even v) (he : 3*v = 2*e) :
    (2 : ℂ)^e * (-1 : ℂ)^(v/2) * (3 * Complex.I / 4)^v =
      (3 : ℂ)^v * (2 : ℂ)^(v/2) / (2 : ℂ)^v := by
  obtain ⟨k,hk⟩ := hv
  have hv' : v = 2*k := by omega
  have he' : e = 3*k := by omega
  rw [hv', he']
  have hdiv : (2*k)/2 = k := by omega
  rw [hdiv]
  calc
    (2 : ℂ)^(3*k) * (-1 : ℂ)^k * (3 * Complex.I / 4)^(2*k) =
        ((2 : ℂ)^3 * (-1) * (3 * Complex.I / 4)^2)^k := by
      simp only [mul_pow, pow_mul]
    _ = ((3 : ℂ)^2 * 2 / (2 : ℂ)^2)^k := by
      congr 1
      norm_num [mul_pow, div_pow, Complex.I_sq]
    _ = (3 : ℂ)^(2*k) * (2 : ℂ)^k / (2 : ℂ)^(2*k) := by
      simp only [div_pow, mul_pow, pow_mul]

theorem complex_fEvaluation {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e) :
    (ClosedColorGraph.fEvaluation g : ℂ) =
      (ClosedColorGraph.realEvaluation g : ℂ) / (2 : ℂ)^v := by
  rw [ClosedColorGraph.fEvaluation_eq_scaled_integer, ← ClosedColorGraph.realEvaluation_eq_integer]
  simp

/-- The exact three-layer trace identity for actual sequential dipole maps,
actual adjoint matrices, and an actual color-ordered cubic graph. No
bipartiteness or assumed factorization/expansion premise is used. -/
theorem graphWord_trace {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) (hlabel : ∀ x p, label (g.incidence (x,p)).1 = p) :
    Matrix.trace (wordObservable (graphWord g label)) =
      (3 : ℂ)^v * (2 : ℂ)^(v/2) * (ClosedColorGraph.fEvaluation g : ℂ) := by
  rw [graphWord_trace_G g label hlabel]
  rw [trace_scalar_coefficient v e (ColoredMatching.vertex_count_even g label hlabel)
    (ClosedColorGraph.cubic_port_count g), complex_fEvaluation]
  ring

/-- Normalized maximally-mixed trace, with the requested coefficient. -/
theorem graphWord_normalized_trace {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) (hlabel : ∀ x p, label (g.incidence (x,p)).1 = p) :
    Matrix.trace (wordObservable (graphWord g label)) / (8 : ℂ)^v =
      ((3 : ℂ)^v * (2 : ℂ)^(v/2) / (8 : ℂ)^v) *
        (ClosedColorGraph.fEvaluation g : ℂ) := by
  rw [graphWord_trace g label hlabel]
  ring

theorem graphWord_maximallyMixed {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) (hlabel : ∀ x p, label (g.incidence (x,p)).1 = p) :
    Matrix.trace (maximallyMixed v * wordObservable (graphWord g label)) =
      ((3 : ℂ)^v * (2 : ℂ)^(v/2) / (8 : ℂ)^v) *
        (ClosedColorGraph.fEvaluation g : ℂ) := by
  rw [maximallyMixed_pairing, graphWord_normalized_trace g label hlabel]

theorem graphWord_length {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) : (graphWord g label).length = e := by
  simp only [graphWord, List.length_map, ColoredEdgeOrder.edgeOrder_length]

theorem graphWord_distinct_endpoints {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) (hlabel : ∀ x p, label (g.incidence (x,p)).1 = p)
    (ij : Fin v × Fin v) (hij : ij ∈ graphWord g label) : ij.1 ≠ ij.2 := by
  obtain ⟨edge,he,rfl⟩ := List.mem_map.mp hij
  exact edgeEnds_distinct g label hlabel edge

/-- The actual dipole word for a chain-expanded six-vertex gadget query. -/
def queryWord {m e : ℕ} (W : ClosedFourWiring m e) (n : ℕ) :=
  graphWord (EdgeColoredGadget.colorOrderedQueryGraph W n)
    EdgeColoredGadget.expandedEdgeLabel

theorem queryWord_trace {m e : ℕ} (W : ClosedFourWiring m e) (n : ℕ) :
    Matrix.trace (wordObservable (queryWord W n)) =
      (3 : ℂ)^((m*(n+1))*6) * (2 : ℂ)^(((m*(n+1))*6)/2) *
        (ClosedColorGraph.fEvaluation (ChainGadget.queryGraph W n) : ℂ) := by
  simpa only [queryWord, EdgeColoredGadget.colorOrderedQuery_fEvaluation] using
    graphWord_trace (EdgeColoredGadget.colorOrderedQueryGraph W n)
      EdgeColoredGadget.expandedEdgeLabel
      (EdgeColoredGadget.colorOrderedGraph_port_labels (ChainGadget.chainWiring W n))

theorem queryWord_maximallyMixed {m e : ℕ} (W : ClosedFourWiring m e) (n : ℕ) :
    Matrix.trace (maximallyMixed ((m*(n+1))*6) * wordObservable (queryWord W n)) =
      ((3 : ℂ)^((m*(n+1))*6) * (2 : ℂ)^(((m*(n+1))*6)/2) /
        (8 : ℂ)^((m*(n+1))*6)) *
        (ClosedColorGraph.fEvaluation (ChainGadget.queryGraph W n) : ℂ) := by
  simpa only [queryWord, EdgeColoredGadget.colorOrderedQuery_fEvaluation] using
    graphWord_maximallyMixed (EdgeColoredGadget.colorOrderedQueryGraph W n)
      EdgeColoredGadget.expandedEdgeLabel
      (EdgeColoredGadget.colorOrderedGraph_port_labels (ChainGadget.chainWiring W n))

theorem queryWord_length {m e : ℕ} (W : ClosedFourWiring m e) (n : ℕ) :
    (queryWord W n).length = (m*(n+1))*7+(m*(n*2)+e) :=
  graphWord_length _ _

#print axioms queryWord_trace
#print axioms queryWord_maximallyMixed
#print axioms queryWord_length

#print axioms graphWord_trace_G
#print axioms trace_scalar_coefficient
#print axioms graphWord_trace
#print axioms graphWord_normalized_trace
#print axioms graphWord_maximallyMixed
#print axioms graphWord_distinct_endpoints

#print axioms fixedLocalWord_three_layers
#print axioms graphWord_trace_local_expansion

#print axioms middle_sign_product
#print axioms middle_orientation_sum

#print axioms orientedDipole_tensor
#print axioms wordObservable_expansion
#print axioms word_trace_expansion

#print axioms tensorProduct_mul
#print axioms tensorProduct_trace
#print axioms tensorProduct_one
#print axioms tensorProduct_localAdjoint
#print axioms orientedTriple_trace
end Color.ThreeLayerTrace
