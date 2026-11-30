/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna


Adapted permutation-only portion from EdgeInsertion.lean at
mysticflounder/lean-formalizations, commit db02244c25aecd74eb96d9186c922387824c1258.
Local adaptation for Lean/Mathlib 4.24; map carrier sections omitted.
-/
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Sign
open Equiv Equiv.Perm

namespace CombinatorialMap.EdgeInsertion

open scoped BigOperators

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The `SameCycle` quotient of a permutation on a `Fintype` is finite. (Matches
the carrier's `Fintype M.Vertex` instance, also via `Fintype.ofFinite`.) -/
noncomputable instance instFintypeQuotientSameCycle (f : Perm α) :
    Fintype (Quotient (Equiv.Perm.SameCycle.setoid f)) :=
  Fintype.ofFinite _

/-- The number of orbits of a permutation `f` acting on `α`, i.e. the number of
`SameCycle` equivalence classes (fixed points count as singleton orbits). This is
the abstract cardinality the carrier uses for `Vertex`/`Edge`/`Face`. -/
noncomputable def orbitCount (f : Perm α) : ℕ :=
  Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid f))

/-! ### The bridge: `orbitCount` in terms of support and cycle factors

`orbitCount f = (card α − #support) + #cycleFactorsFinset`. The `SameCycle`
quotient splits as fixed-point singleton classes (one per non-support point) plus
support classes (one per cycle factor of `f`). We exhibit an explicit
`Equiv` to `{x // f x = x} ⊕ f.cycleFactorsFinset` and count. -/

/-- Forward map of the bridge equivalence, on representatives: a fixed point goes
to itself in the left summand; a moved point goes to its cycle factor on the
right. -/
private noncomputable def bridgeToFun (f : Perm α) (x : α) :
    {x : α // f x = x} ⊕ (f.cycleFactorsFinset : Finset (Perm α)) :=
  if hx : f x = x then Sum.inl ⟨x, hx⟩
  else Sum.inr ⟨f.cycleOf x, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
    (Equiv.Perm.mem_support.mpr hx)⟩

/-- `bridgeToFun` is constant on `SameCycle` classes, hence descends to the
quotient. -/
private lemma bridgeToFun_sameCycle (f : Perm α) {x y : α}
    (h : f.SameCycle x y) : bridgeToFun f x = bridgeToFun f y := by
  unfold bridgeToFun
  by_cases hx : f x = x
  · -- x fixed ⟹ x = y, so y fixed too
    have hxy : x = y := h.eq_of_left hx
    subst hxy
    rw [dif_pos hx]
  · -- x moved ⟹ y moved, same cycle factor
    have hy : f y ≠ y := by
      intro hyfix
      exact hx (h.eq_of_right hyfix ▸ hyfix)
    rw [dif_neg hx, dif_neg hy]
    congr 1
    exact Subtype.ext h.cycleOf_eq

/-- The bridge equivalence: the `SameCycle` quotient is fixed points plus cycle
factors. -/
private noncomputable def bridgeEquiv (f : Perm α) :
    Quotient (Equiv.Perm.SameCycle.setoid f) ≃
      ({x : α // f x = x} ⊕ (f.cycleFactorsFinset : Finset (Perm α))) where
  toFun := Quotient.lift (bridgeToFun f) (fun _ _ h => bridgeToFun_sameCycle f h)
  invFun := fun s => s.elim
    (fun x => Quotient.mk (Equiv.Perm.SameCycle.setoid f) x.1)
    (fun σ => Quotient.mk (Equiv.Perm.SameCycle.setoid f)
      (((Equiv.Perm.mem_cycleFactorsFinset_iff.mp σ.2).1.nonempty_support).choose))
  left_inv := by
    intro q
    induction q using Quotient.ind with
    | _ x =>
      change Sum.elim _ _ (bridgeToFun f x) = _
      unfold bridgeToFun
      by_cases hx : f x = x
      · rw [dif_pos hx]; rfl
      · rw [dif_neg hx]
        change Quotient.mk _ _ = Quotient.mk _ x
        -- the chosen point of (cycleOf x).support is SameCycle with x
        have hmem := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp
          (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
            (Equiv.Perm.mem_support.mpr hx))).1.nonempty_support.choose_spec
        rw [Quotient.eq]
        change f.SameCycle _ x
        exact ((Equiv.Perm.mem_support_cycleOf_iff' hx).mp hmem).symm
  right_inv := by
    intro s
    cases s with
    | inl x =>
      change Quotient.lift _ _ (Quotient.mk _ x.1) = _
      change bridgeToFun f x.1 = _
      unfold bridgeToFun
      rw [dif_pos x.2]
    | inr σ =>
      change Quotient.lift _ _ (Quotient.mk _ _) = _
      change bridgeToFun f _ = _
      set a := (((Equiv.Perm.mem_cycleFactorsFinset_iff.mp σ.2).1.nonempty_support).choose)
        with ha
      have haσ : a ∈ (σ.1).support :=
        (Equiv.Perm.mem_cycleFactorsFinset_iff.mp σ.2).1.nonempty_support.choose_spec
      have hfa : f a ≠ a := by
        have h2 := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp σ.2).2 a haσ
        rw [Equiv.Perm.mem_support] at haσ
        rw [← h2]; exact haσ
      unfold bridgeToFun
      rw [dif_neg hfa]
      congr 1
      apply Subtype.ext
      change f.cycleOf a = σ.1
      exact (Equiv.Perm.cycle_is_cycleOf haσ σ.2).symm

/-- The number of fixed points of `f` is `card α − #support`. -/
private lemma card_fixed_eq (f : Perm α) :
    Fintype.card {x : α // f x = x} = Fintype.card α - f.support.card := by
  classical
  -- partition `univ` by membership in `support`
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset α)) (p := fun x => x ∈ f.support)
  rw [Finset.card_univ] at hpart
  -- the support-filter is `support` itself
  have hpos : ((Finset.univ : Finset α).filter (fun x => x ∈ f.support)) = f.support := by
    ext x; simp
  -- the complement-filter is the fixed-point subtype's finset
  have hneg : ((Finset.univ : Finset α).filter (fun x => x ∉ f.support)).card
      = Fintype.card {x : α // f x = x} := by
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mem_support]
    tauto
  rw [hpos, hneg] at hpart
  omega

/-- **The bridge.** `orbitCount f = (card α − #support) + #cycleFactorsFinset`. -/
theorem orbitCount_eq (f : Perm α) :
    orbitCount f = (Fintype.card α - f.support.card) + f.cycleFactorsFinset.card := by
  unfold orbitCount
  rw [Fintype.card_congr (bridgeEquiv f), Fintype.card_sum, Fintype.card_coe, card_fixed_eq]

/-- `Multiset.card f.cycleType = #f.cycleFactorsFinset`. -/
lemma card_cycleType_eq_card_cycleFactorsFinset (f : Perm α) :
    Multiset.card f.cycleType = f.cycleFactorsFinset.card := by
  rw [Equiv.Perm.cycleType, Multiset.card_map]; rfl

/-- The bridge in `cycleType` form: `orbitCount f = card α − #support + #cycleType`. -/
theorem orbitCount_eq_cycleType (f : Perm α) :
    orbitCount f = (Fintype.card α - f.support.card) + Multiset.card f.cycleType := by
  rw [orbitCount_eq, card_cycleType_eq_card_cycleFactorsFinset]

/-! ### Parity of `orbitCount` flips under a transposition

From `sign (swap p q * π) = − sign π` and `sign f = (−1)^(#support + #cycleType)`,
the parity of `#support + #cycleType` flips, hence (via the bridge) the parity of
`orbitCount` flips. This pins the ±1 to be ODD; combined with a magnitude bound it
gives exactly ±1. -/

/-- `support.card ≤ card α` for any permutation. -/
private lemma support_card_le (f : Perm α) : f.support.card ≤ Fintype.card α := by
  rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)

/-- `(-1 : ℤˣ)` to powers differing by an even amount agree. -/
private lemma neg_one_zpow_add_two_mul (a k : ℕ) :
    (-1 : ℤˣ) ^ (a + 2 * k) = (-1 : ℤˣ) ^ a := by
  rw [pow_add, pow_mul]
  simp [pow_succ]

/-- The sign of `f` as a parity of `orbitCount f` and `card α`:
`sign f = (-1) ^ (orbitCount f + card α)`. -/
lemma sign_eq_orbitCount_parity (f : Perm α) :
    Equiv.Perm.sign f = (-1 : ℤˣ) ^ (orbitCount f + Fintype.card α) := by
  rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sum_cycleType]
  -- exponents: LHS `s + C`, RHS `orbitCount + N = (N - s + C) + N`.
  have hle := support_card_le f
  set s := f.support.card
  set C := Multiset.card f.cycleType
  set N := Fintype.card α
  -- the RHS exponent equals `(s + C) + 2 * (N - s)`
  have hexp : orbitCount f + N = (s + C) + 2 * (N - s) := by
    rw [orbitCount_eq_cycleType]; omega
  rw [hexp, neg_one_zpow_add_two_mul]

/-- `(-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ (a % 2)`. -/
private lemma neg_one_pow_eq_pow_mod_two (a : ℕ) :
    (-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ (a % 2) := by
  conv_lhs => rw [show a = a % 2 + 2 * (a / 2) from by omega]
  rw [neg_one_zpow_add_two_mul]

/-- Two `(-1 : ℤˣ)` powers agree iff the exponents have equal parity. -/
private lemma neg_one_zpow_eq_iff_parity (a b : ℕ) :
    ((-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ b) ↔ (a % 2 = b % 2) := by
  rw [neg_one_pow_eq_pow_mod_two a, neg_one_pow_eq_pow_mod_two b]
  constructor
  · intro h
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      rw [ha, hb] at h ⊢ <;> first | rfl | (exfalso; revert h; decide)
  · intro h; rw [h]

/-- **Parity flip.** `orbitCount (swap p q * f)` and `orbitCount f` have opposite
parity when `p ≠ q`. -/
lemma orbitCount_swap_mul_parity (f : Perm α) {p q : α} (hpq : p ≠ q) :
    orbitCount (Equiv.swap p q * f) % 2 ≠ orbitCount f % 2 := by
  intro hpar
  -- sign(swap p q * f) = - sign f, but the parity of the orbit-count-based exponents agree
  have hsg : Equiv.Perm.sign (Equiv.swap p q * f) = - Equiv.Perm.sign f := by
    rw [map_mul, Equiv.Perm.sign_swap hpq]; simp
  rw [sign_eq_orbitCount_parity, sign_eq_orbitCount_parity] at hsg
  -- both sides as ±1 powers; the parities of exponents agree by hpar, contradicting the sign
  have hexp_par : (orbitCount (Equiv.swap p q * f) + Fintype.card α) % 2
      = (orbitCount f + Fintype.card α) % 2 := by omega
  rw [← neg_one_zpow_eq_iff_parity] at hexp_par
  rw [hexp_par] at hsg
  -- hsg : (-1)^e = - (-1)^e, impossible for a unit (apply the injection `ℤˣ → ℤ`)
  have hval := congrArg (Units.val) hsg
  simp only [Units.val_neg] at hval
  -- hval : (↑((-1)^e) : ℤ) = - ↑((-1)^e); but a unit value is ≠ 0 — contradiction
  have hu : ((-1 : ℤˣ) ^ (orbitCount f + Fintype.card α) : ℤˣ).val ≠ 0 :=
    Units.ne_zero ((-1 : ℤˣ) ^ (orbitCount f + Fintype.card α))
  set c : ℤ := ((-1 : ℤˣ) ^ (orbitCount f + Fintype.card α) : ℤˣ).val with hc
  exact hu (by omega)

/-- **Parity flip (≠ form).** When `p ≠ q`, `orbitCount (swap p q * f) ≠ orbitCount f`. -/
lemma orbitCount_swap_mul_ne (f : Perm α) {p q : α} (hpq : p ≠ q) :
    orbitCount (Equiv.swap p q * f) ≠ orbitCount f := by
  intro h
  exact orbitCount_swap_mul_parity f hpq (by rw [h])

/-! ### Magnitude bound via the setoid join (route for the exact ±1)

The clean, cycle-combinatorics-free route to `|orbitCount (swap p q * f) −
orbitCount f| ≤ 1`. Let `J := SameCycle.setoid f ⊔ ⟨pair p q⟩`, the partition of
`f` with the classes of `p` and `q` identified.

* **Monotonicity** (`card_quotient_mono_of_le`, PROVEN below): a finer setoid has at
  least as many classes — `Quot.factor` gives a surjection of quotients.
* `SameCycle (swap p q * f) ≤ J`: each `g`-step `g x = (p q)(f x)` is an `f`-step
  (hence `≤ J`) possibly composed with the `p~q` link (in `J`); induct on the
  `SameCycle` witness. Hence `orbitCount J ≤ orbitCount (swap p q * f)` and
  (taking `f` for `g`, as `SameCycle f ≤ J` trivially) `orbitCount J ≤ orbitCount f`.
* **One-link bound**: `orbitCount f ≤ orbitCount J + 1` and
  `orbitCount (swap p q * f) ≤ orbitCount J + 1` — adjoining a single pair to a
  setoid drops the class count by at most one, proved below in
  `orbitCount_le_join_succ`.

Together: both counts lie in `{orbitCount J, orbitCount J + 1}`, so they differ by
at most 1. With the parity flip (they are unequal) this pins `|Δ| = 1`. -/

omit [DecidableEq α] in
/-- **Monotonicity of class count.** If `s` refines `t` (`s.r x y → t.r x y`),
then `t` has at most as many classes as `s`. Stated with `Nat.card` to avoid
`Fintype (Quotient _)` instance plumbing in the statement. -/
lemma card_quotient_mono_of_le {s t : Setoid α} (h : s ≤ t) :
    Nat.card (Quotient t) ≤ Nat.card (Quotient s) := by
  haveI : Fintype (Quotient s) := Fintype.ofFinite _
  haveI : Fintype (Quotient t) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  -- the canonical surjection `Quotient s ↠ Quotient t` (well-defined since s ≤ t)
  refine Fintype.card_le_of_surjective
    (fun a => Quotient.liftOn a (Quotient.mk t) (fun x y hxy => Quotient.sound (h hxy))) ?_
  intro q
  induction q using Quotient.ind with
  | _ x => exact ⟨Quotient.mk s x, rfl⟩

omit [DecidableEq α] in
/-- `orbitCount` as a `Nat.card`. -/
lemma orbitCount_eq_natCard (f : Perm α) :
    orbitCount f = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) := by
  rw [orbitCount, Nat.card_eq_fintype_card]

open Relation in
omit [DecidableEq α] [Fintype α] in
/-- If an equivalence relation `E` links every point to its `g`-image, it links any
two points in the same `g`-cycle. -/
private lemma sameCycle_le_of_step {g : Perm α} {E : Setoid α}
    (hstep : ∀ x, E x (g x)) {x y : α} (h : g.SameCycle x y) : E x y := by
  obtain ⟨i, rfl⟩ := h
  -- `E x ((g ^ i) x)` for every integer `i`, by induction
  suffices hall : ∀ j : ℤ, E x ((g ^ j) x) by exact hall i
  intro j
  induction j using Int.induction_on with
  | zero => simpa only [zpow_zero, one_apply] using E.refl' x
  | succ n ih =>
      have hstepn : (g ^ (n + 1 : ℤ)) x = g ((g ^ (n : ℤ)) x) := by
        rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      rw [hstepn]
      exact E.trans' ih (hstep _)
  | pred n ih =>
      -- step down: `(g^(-n-1)) x = g⁻¹ ((g^(-n)) x)`, and `E a (g⁻¹ a)` from `E (g⁻¹ a) a`
      have hgi : ∀ a, E a (g⁻¹ a) := by
        intro a
        have hstepa := hstep (g⁻¹ a)
        have hc : g (g⁻¹ a) = a := g.apply_symm_apply a
        rw [hc] at hstepa
        exact E.symm' hstepa
      have hstepn : (g ^ (-n - 1 : ℤ)) x = g⁻¹ ((g ^ (-n : ℤ)) x) := by
        rw [show (-(n : ℤ) - 1 : ℤ) = (-1) + (-n) by ring, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply]
      rw [hstepn]
      exact E.trans' ih (hgi _)

open Relation in
/-- The "joined" setoid: `f`'s cycle partition with the classes of `p` and `q`
identified. Built as the equivalence closure of `SameCycle f` together with the
single link `p ~ q`. -/
private def joinSetoid (f : Perm α) (p q : α) : Setoid α :=
  EqvGen.setoid (fun x y => f.SameCycle x y ∨ (x = p ∧ y = q) ∨ (x = q ∧ y = p))

open Relation in
omit [DecidableEq α] [Fintype α] in
/-- The link generator sits in `joinSetoid`. -/
private lemma link_le_join (f : Perm α) (p q : α) :
    (joinSetoid f p q).r p q :=
  EqvGen.rel _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))

open Relation in
omit [DecidableEq α] [Fintype α] in
/-- `SameCycle f` refines `joinSetoid`. -/
private lemma sameCycle_le_join (f : Perm α) (p q : α) :
    Equiv.Perm.SameCycle.setoid f ≤ joinSetoid f p q := by
  intro x y h
  exact EqvGen.rel _ _ (Or.inl h)

open Relation in
omit [Fintype α] in
/-- `SameCycle (swap p q * f)` refines `joinSetoid f p q`: a `g`-step is an
`f`-step possibly composed with the `p ~ q` link. -/
private lemma sameCycle_swap_mul_le_join (f : Perm α) (p q : α) :
    Equiv.Perm.SameCycle.setoid (Equiv.swap p q * f) ≤ joinSetoid f p q := by
  intro x y h
  -- it suffices that `joinSetoid` links every `x` to `(swap p q * f) x`
  refine sameCycle_le_of_step (g := Equiv.swap p q * f) (E := joinSetoid f p q) ?_ h
  intro z
  have hfz : (Equiv.swap p q * f) z = Equiv.swap p q (f z) := rfl
  -- `joinSetoid` links `z` to `f z`
  have hzf : (joinSetoid f p q).r z (f z) :=
    EqvGen.rel _ _ (Or.inl (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)))
  rw [hfz]
  by_cases h1 : f z = p
  · -- swap p q (f z) = q, and z ~ f z = p ~ q
    rw [h1, Equiv.swap_apply_left]
    rw [h1] at hzf
    exact (joinSetoid f p q).trans' hzf (link_le_join f p q)
  · by_cases h2 : f z = q
    · rw [h2, Equiv.swap_apply_right]
      rw [h2] at hzf
      exact (joinSetoid f p q).trans' hzf ((joinSetoid f p q).symm' (link_le_join f p q))
    · -- swap fixes f z
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact hzf

open Relation in
omit [DecidableEq α] [Fintype α] in
/-- **Characterization of `joinSetoid`.** Two points are joined iff they are
`f`-same-cycle, or one is `f`-same-cycle with `p` and the other with `q`. The only
new identification beyond `SameCycle f` is the merge of the `p`- and `q`-classes. -/
private lemma join_characterization (f : Perm α) (p q : α) {x y : α}
    (h : (joinSetoid f p q).r x y) :
    f.SameCycle x y ∨ (f.SameCycle x p ∧ f.SameCycle y q) ∨ (f.SameCycle x q ∧ f.SameCycle y p) := by
  -- the RHS predicate `P x y`
  induction h with
  | rel x y hxy =>
      rcases hxy with hsc | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hsc
      · exact Or.inr (Or.inl ⟨SameCycle.refl _ _, SameCycle.refl _ _⟩)
      · exact Or.inr (Or.inr ⟨SameCycle.refl _ _, SameCycle.refl _ _⟩)
  | refl x => exact Or.inl (SameCycle.refl _ _)
  | symm x y _ ih =>
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
  | trans x y z _ _ ihxy ihyz =>
      rcases ihxy with hxy | ⟨hxp, hyq⟩ | ⟨hxq, hyp⟩
      · -- x ~ y
        rcases ihyz with hyz | ⟨hyp, hzq⟩ | ⟨hyq, hzp⟩
        · exact Or.inl (hxy.trans hyz)
        · exact Or.inr (Or.inl ⟨hxy.trans hyp, hzq⟩)
        · exact Or.inr (Or.inr ⟨hxy.trans hyq, hzp⟩)
      · -- x ~ p, y ~ q
        rcases ihyz with hyz | ⟨hyp, hzq⟩ | ⟨hyq, hzp⟩
        · exact Or.inr (Or.inl ⟨hxp, hyz.symm.trans hyq⟩)
        · -- y ~ p and y ~ q ⟹ p ~ z via y; so x ~ p ~ z ⟹ x ~ z
          exact Or.inl (hxp.trans (hyp.symm.trans (hyq.trans hzq.symm)))
        · -- z ~ p and x ~ p ⟹ x ~ z
          exact Or.inl (hxp.trans hzp.symm)
      · -- x ~ q, y ~ p
        rcases ihyz with hyz | ⟨hyp, hzq⟩ | ⟨hyq, hzp⟩
        · exact Or.inr (Or.inr ⟨hxq, hyz.symm.trans hyp⟩)
        · -- z ~ q and x ~ q ⟹ x ~ z
          exact Or.inl (hxq.trans hzq.symm)
        · -- y ~ q and y ~ p ⟹ q ~ z via y; x ~ q ~ z ⟹ x ~ z
          exact Or.inl (hxq.trans (hyq.symm.trans (hyp.trans hzp.symm)))

/-- The raw function on representatives for `joinInj`: send a `q`-class point to
`none`, any other to `some` of its `joinSetoid` class. -/
private noncomputable def joinInjFun (f : Perm α) (p q : α) (x : α) :
    Option (Quotient (joinSetoid f p q)) := by
  classical
  exact if f.SameCycle x q then none else some (Quotient.mk (joinSetoid f p q) x)

private lemma joinInjFun_sameCycle (f : Perm α) (p q : α) {x y : α}
    (h : f.SameCycle x y) : joinInjFun f p q x = joinInjFun f p q y := by
  classical
  unfold joinInjFun
  by_cases hxq : f.SameCycle x q
  · rw [if_pos hxq, if_pos (h.symm.trans hxq)]
  · rw [if_neg hxq, if_neg (fun hyq => hxq (h.trans hyq))]
    congr 1
    exact Quotient.sound (sameCycle_le_join f p q h)

/-- The injection `Quotient (SameCycle f) ↪ Option (Quotient (joinSetoid f p q))`
witnessing the one-link bound. Injective because the only `joinSetoid` merge of
distinct `f`-classes is the `{p-class, q-class}` pair (`join_characterization`). -/
private noncomputable def joinInj (f : Perm α) (p q : α) :
    Quotient (Equiv.Perm.SameCycle.setoid f) → Option (Quotient (joinSetoid f p q)) :=
  Quotient.lift (joinInjFun f p q) (fun _ _ h => joinInjFun_sameCycle f p q h)

@[simp] private lemma joinInj_mk (f : Perm α) (p q : α) (x : α) :
    joinInj f p q (Quotient.mk _ x) = joinInjFun f p q x := rfl

private lemma joinInj_injective (f : Perm α) (p q : α) :
    Function.Injective (joinInj f p q) := by
  classical
  intro a b hab
  induction a using Quotient.ind with
  | _ x =>
  induction b using Quotient.ind with
  | _ y =>
    rw [joinInj_mk, joinInj_mk] at hab
    unfold joinInjFun at hab
    by_cases hxq : f.SameCycle x q <;> by_cases hyq : f.SameCycle y q
    · -- both q-class
      exact Quotient.sound (hxq.trans hyq.symm)
    · rw [if_pos hxq, if_neg hyq] at hab; exact absurd hab (by simp)
    · rw [if_neg hxq, if_pos hyq] at hab; exact absurd hab (by simp)
    · -- both `some`; `J x y` and neither is `q`-class ⟹ `f.SameCycle x y`
      rw [if_neg hxq, if_neg hyq, Option.some.injEq] at hab
      have hJ : (joinSetoid f p q).r x y := Quotient.exact hab
      rcases join_characterization f p q hJ with h | ⟨_, hyq'⟩ | ⟨hxq', _⟩
      · exact Quotient.sound h
      · exact absurd hyq' hyq
      · exact absurd hxq' hxq

/-- **One-link bound.** Adjoining the single pair `p ~ q` to `f`'s cycle partition
drops the class count by at most one: `orbitCount f ≤ Nat.card (Quotient J) + 1`. -/
private lemma orbitCount_le_join_succ (f : Perm α) (p q : α) :
    orbitCount f ≤ Nat.card (Quotient (joinSetoid f p q)) + 1 := by
  haveI : Fintype (Quotient (joinSetoid f p q)) := Fintype.ofFinite _
  have hcard : Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid f))
      ≤ Fintype.card (Option (Quotient (joinSetoid f p q))) :=
    Fintype.card_le_of_injective _ (joinInj_injective f p q)
  rw [Fintype.card_option] at hcard
  rw [orbitCount, show Nat.card (Quotient (joinSetoid f p q))
    = Fintype.card (Quotient (joinSetoid f p q)) from Nat.card_eq_fintype_card]
  exact hcard

omit [DecidableEq α] in
/-- `Nat.card (Quotient (joinSetoid f p q)) ≤ orbitCount f` (the join is coarser
than `f`'s cycle partition). -/
private lemma natCard_join_le_orbitCount (f : Perm α) (p q : α) :
    Nat.card (Quotient (joinSetoid f p q)) ≤ orbitCount f := by
  rw [orbitCount_eq_natCard]
  exact card_quotient_mono_of_le (sameCycle_le_join f p q)

/-- **Lipschitz bound (upper).** A transposition raises the orbit count by at most
one: `orbitCount (swap p q * f) ≤ orbitCount f + 1`. -/
lemma orbitCount_swap_mul_le_succ (f : Perm α) (p q : α) :
    orbitCount (Equiv.swap p q * f) ≤ orbitCount f + 1 := by
  -- one-link bound on `g := swap p q * f`, then lower-bound its join by `orbitCount f`
  set g := Equiv.swap p q * f with hg
  -- `f = swap p q * g`, so `SameCycle f ≤ joinSetoid g p q`
  have hfg : f = Equiv.swap p q * g := by
    rw [hg, ← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hle : Equiv.Perm.SameCycle.setoid f ≤ joinSetoid g p q := by
    rw [hfg]; exact sameCycle_swap_mul_le_join g p q
  calc orbitCount g ≤ Nat.card (Quotient (joinSetoid g p q)) + 1 := orbitCount_le_join_succ g p q
    _ ≤ orbitCount f + 1 := by
        have := card_quotient_mono_of_le hle
        rw [orbitCount_eq_natCard]; omega

/-- **Lipschitz bound (lower).** `orbitCount f ≤ orbitCount (swap p q * f) + 1`,
the reverse bound, by applying the upper bound to `g` (`f = swap p q * g`). -/
lemma orbitCount_le_swap_mul_succ (f : Perm α) (p q : α) :
    orbitCount f ≤ orbitCount (Equiv.swap p q * f) + 1 := by
  have h := orbitCount_swap_mul_le_succ (Equiv.swap p q * f) p q
  rwa [← mul_assoc, Equiv.swap_mul_self, one_mul] at h

/-- **Exact magnitude (±1).** When `p ≠ q`, the orbit count changes by exactly one
under multiplication by the transposition `swap p q`. -/
theorem orbitCount_swap_mul_eq_or (f : Perm α) {p q : α} (hpq : p ≠ q) :
    orbitCount (Equiv.swap p q * f) = orbitCount f + 1 ∨
      orbitCount f = orbitCount (Equiv.swap p q * f) + 1 := by
  have hup := orbitCount_swap_mul_le_succ f p q
  have hlo := orbitCount_le_swap_mul_succ f p q
  have hne := orbitCount_swap_mul_ne f hpq
  omega

/-! ### Direction: which sign of ±1 occurs (keyed on `f.SameCycle p q`)

When `p, q` already lie in the same `f`-cycle, the link `p ~ q` is redundant, so
`joinSetoid f p q = SameCycle.setoid f` and `orbitCount (swap p q * f)` is pinned
to `orbitCount f + 1` (split). -/

open Relation in
omit [DecidableEq α] [Fintype α] in
/-- If `p, q` are in the same `f`-cycle, adjoining the link `p ~ q` changes
nothing: `joinSetoid f p q = SameCycle.setoid f`. -/
private lemma join_eq_of_sameCycle {f : Perm α} {p q : α} (h : f.SameCycle p q) :
    joinSetoid f p q = Equiv.Perm.SameCycle.setoid f := by
  refine le_antisymm ?_ (sameCycle_le_join f p q)
  -- the generators of `joinSetoid` are all already `SameCycle f`-related
  refine Setoid.eqvGen_le (fun x y hxy => ?_)
  rcases hxy with hsc | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hsc
  · exact h
  · exact h.symm

omit [Fintype α] in
/-- In the split case, multiplying by `swap p q` only subdivides an existing
cycle: every `(swap p q * f)`-cycle is contained in an `f`-cycle. -/
theorem sameCycle_swap_mul_le_of_sameCycle {f : Perm α} {p q : α}
    (h : f.SameCycle p q) :
    Equiv.Perm.SameCycle.setoid (Equiv.swap p q * f) ≤
      Equiv.Perm.SameCycle.setoid f := by
  rw [← join_eq_of_sameCycle h]
  exact sameCycle_swap_mul_le_join f p q

/-- **Split direction.** If `p, q` share an `f`-cycle then the orbit count goes up
by one: `orbitCount (swap p q * f) = orbitCount f + 1`. -/
theorem orbitCount_swap_mul_of_sameCycle (f : Perm α) {p q : α} (hpq : p ≠ q)
    (h : f.SameCycle p q) : orbitCount (Equiv.swap p q * f) = orbitCount f + 1 := by
  -- lower bound on `orbitCount g` via the join (which equals `SameCycle f` here)
  have hge : orbitCount f ≤ orbitCount (Equiv.swap p q * f) := by
    have hmono := card_quotient_mono_of_le (sameCycle_swap_mul_le_join f p q)
    rw [join_eq_of_sameCycle h] at hmono
    rw [orbitCount_eq_natCard, orbitCount_eq_natCard (Equiv.swap p q * f)]
    exact hmono
  have hup := orbitCount_swap_mul_le_succ f p q
  have hne := orbitCount_swap_mul_ne f hpq
  omega

/-- In the split case, the two cut points land in different cycles after the
transposition. -/
theorem not_sameCycle_swap_mul_of_sameCycle (f : Perm α) {p q : α} (hpq : p ≠ q)
    (h : f.SameCycle p q) : ¬ (Equiv.swap p q * f).SameCycle p q := by
  intro hg
  have hsplit := orbitCount_swap_mul_of_sameCycle f hpq h
  have hsplit_again := orbitCount_swap_mul_of_sameCycle (Equiv.swap p q * f) hpq hg
  have hcancel : Equiv.swap p q * (Equiv.swap p q * f) = f := by
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  rw [hcancel] at hsplit_again
  omega

/-- Target pool for a split cycle: every old `f`-orbit except the orbit of `p`,
plus the two new cycles created by the split. -/
abbrev SplitCyclePool (f : Perm α) (p : α) :=
  {r : Quotient (Equiv.Perm.SameCycle.setoid f) //
    r ≠ Quotient.mk (Equiv.Perm.SameCycle.setoid f) p} ⊕ Fin 2

noncomputable instance instFintypeSplitCyclePool (f : Perm α) (p : α) :
    Fintype (SplitCyclePool f p) := by
  classical
  infer_instance

/-- Representative-level classifier for the quotient after a split transposition.
It sends points outside the split `f`-cycle to their old `f`-orbit, and points in
the split cycle to the new side containing `p` or to the other side. -/
private noncomputable def splitCycleQuotToFun (f : Perm α) {p q : α}
    (_hpq : p ≠ q) (_h : f.SameCycle p q) (x : α) :
    SplitCyclePool f p :=
  if hx : f.SameCycle x p then
    if (Equiv.swap p q * f).SameCycle x p then Sum.inr 0 else Sum.inr 1
  else
    Sum.inl ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid f) x, by
      intro hq
      exact hx (Quotient.eq''.mp hq)⟩

/-- The split-cycle classifier is constant on `(swap p q * f)`-orbits. -/
private lemma splitCycleQuotToFun_respects (f : Perm α) {p q : α}
    (hpq : p ≠ q) (h : f.SameCycle p q) {x y : α}
    (hxy : (Equiv.swap p q * f).SameCycle x y) :
    splitCycleQuotToFun f hpq h x = splitCycleQuotToFun f hpq h y := by
  classical
  have hxyf : f.SameCycle x y := sameCycle_swap_mul_le_of_sameCycle h hxy
  unfold splitCycleQuotToFun
  by_cases hx : f.SameCycle x p
  · have hy : f.SameCycle y p := hxyf.symm.trans hx
    by_cases hxp : (Equiv.swap p q * f).SameCycle x p
    · have hyp : (Equiv.swap p q * f).SameCycle y p := hxy.symm.trans hxp
      simp [hx, hy, hxp, hyp]
    · have hyp : ¬ (Equiv.swap p q * f).SameCycle y p := by
        intro hyp
        exact hxp (hxy.trans hyp)
      simp [hx, hy, hxp, hyp]
  · have hy : ¬ f.SameCycle y p := by
      intro hyp
      exact hx (hxyf.trans hyp)
    simp [hx, hy]
    exact Quotient.sound hxyf

/-- Quotient-level classifier for the orbit split caused by `swap p q`. -/
noncomputable def splitCycleQuotMap (f : Perm α) {p q : α}
    (hpq : p ≠ q) (h : f.SameCycle p q) :
    Quotient (Equiv.Perm.SameCycle.setoid (Equiv.swap p q * f)) →
      SplitCyclePool f p :=
  Quotient.lift (splitCycleQuotToFun f hpq h)
    (fun _ _ hxy => splitCycleQuotToFun_respects f hpq h hxy)

/-- A dart outside the split `f`-cycle is carried to its old orbit in the
split-cycle target pool. -/
@[simp] theorem splitCycleQuotMap_mk_of_not_sameCycle (f : Perm α) {p q x : α}
    (hpq : p ≠ q) (h : f.SameCycle p q) (hx : ¬ f.SameCycle x p) :
    splitCycleQuotMap f hpq h
        (Quotient.mk (Equiv.Perm.SameCycle.setoid (Equiv.swap p q * f)) x) =
      Sum.inl ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid f) x, by
        intro hq
        exact hx (Quotient.eq''.mp hq)⟩ := by
  simp [splitCycleQuotMap, splitCycleQuotToFun, hx]

/-- The split-cycle side containing the cut point `p`. -/
@[simp] theorem splitCycleQuotMap_mk_left (f : Perm α) {p q : α}
    (hpq : p ≠ q) (h : f.SameCycle p q) :
    splitCycleQuotMap f hpq h
        (Quotient.mk (Equiv.Perm.SameCycle.setoid (Equiv.swap p q * f)) p) =
      Sum.inr (0 : Fin 2) := by
  have hpp : f.SameCycle p p := Equiv.Perm.SameCycle.refl _ _
  have hgpp : (Equiv.swap p q * f).SameCycle p p := Equiv.Perm.SameCycle.refl _ _
  simp [splitCycleQuotMap, splitCycleQuotToFun, hpp, hgpp]

/-- The split-cycle side containing the other cut point `q`. -/
@[simp] theorem splitCycleQuotMap_mk_right (f : Perm α) {p q : α}
    (hpq : p ≠ q) (h : f.SameCycle p q) :
    splitCycleQuotMap f hpq h
        (Quotient.mk (Equiv.Perm.SameCycle.setoid (Equiv.swap p q * f)) q) =
      Sum.inr (1 : Fin 2) := by
  have hqp : f.SameCycle q p := h.symm
  have hnot : ¬ (Equiv.swap p q * f).SameCycle q p := by
    intro hg
    exact (not_sameCycle_swap_mul_of_sameCycle f hpq h) hg.symm
  simp [splitCycleQuotMap, splitCycleQuotToFun, hqp, hnot]

/-- The split-cycle classifier is onto. -/
theorem splitCycleQuotMap_surjective (f : Perm α) {p q : α}
    (hpq : p ≠ q) (h : f.SameCycle p q) :
    Function.Surjective (splitCycleQuotMap f hpq h) := by
  classical
  intro y
  cases y with
  | inl r =>
      rcases r with ⟨r, hr⟩
      induction r using Quotient.ind with
      | _ x =>
          have hx : ¬ f.SameCycle x p := by
            intro hxp
            exact hr (Quotient.sound hxp)
          refine ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid (Equiv.swap p q * f)) x, ?_⟩
          simp [splitCycleQuotMap, splitCycleQuotToFun, hx]
  | inr i =>
      cases i using Fin.cases with
      | zero =>
          refine ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid (Equiv.swap p q * f)) p, ?_⟩
          have hpp : f.SameCycle p p := Equiv.Perm.SameCycle.refl _ _
          have hgpp : (Equiv.swap p q * f).SameCycle p p := Equiv.Perm.SameCycle.refl _ _
          simp [splitCycleQuotMap, splitCycleQuotToFun, hpp, hgpp]
      | succ i =>
          cases i using Fin.cases with
          | zero =>
              refine ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid (Equiv.swap p q * f)) q, ?_⟩
              have hqp : f.SameCycle q p := h.symm
              have hnot : ¬ (Equiv.swap p q * f).SameCycle q p := by
                intro hg
                exact (not_sameCycle_swap_mul_of_sameCycle f hpq h) hg.symm
              simp [splitCycleQuotMap, splitCycleQuotToFun, hqp, hnot]
          | succ j => exact Fin.elim0 j

omit [DecidableEq α] in
/-- The split-cycle target pool has one more element than the old orbit quotient. -/
theorem card_splitCyclePool (f : Perm α) (p : α) :
    Fintype.card (SplitCyclePool f p) = orbitCount f + 1 := by
  classical
  unfold SplitCyclePool orbitCount
  rw [Fintype.card_sum, Fintype.card_fin]
  have hcompl := Fintype.card_subtype_compl
    (p := fun r : Quotient (Equiv.Perm.SameCycle.setoid f) =>
      r = Quotient.mk (Equiv.Perm.SameCycle.setoid f) p)
  have hsingle :
      Fintype.card {r : Quotient (Equiv.Perm.SameCycle.setoid f) //
          r = Quotient.mk (Equiv.Perm.SameCycle.setoid f) p} = 1 :=
    Fintype.card_subtype_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid f) p)
  rw [hsingle] at hcompl
  rw [hcompl]
  have hnonempty : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid f)) :=
    ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid f) p⟩
  have hpos : 0 < Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid f)) :=
    Fintype.card_pos_iff.mpr hnonempty
  omega

/-- The domain of the split-cycle classifier and its target pool have equal
cardinality. -/
theorem card_splitCycleQuotMap_domain (f : Perm α) {p q : α}
    (hpq : p ≠ q) (h : f.SameCycle p q) :
    Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (Equiv.swap p q * f))) =
      Fintype.card (SplitCyclePool f p) := by
  change orbitCount (Equiv.swap p q * f) = Fintype.card (SplitCyclePool f p)
  rw [orbitCount_swap_mul_of_sameCycle f hpq h, card_splitCyclePool]

/-- Explicit equivalence of orbit quotients after a split transposition with
`old orbits except the split orbit, plus two new sides`. -/
noncomputable def splitCycleQuotEquiv (f : Perm α) {p q : α}
    (hpq : p ≠ q) (h : f.SameCycle p q) :
    Quotient (Equiv.Perm.SameCycle.setoid (Equiv.swap p q * f)) ≃
      SplitCyclePool f p :=
  Equiv.ofBijective (splitCycleQuotMap f hpq h)
    ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨splitCycleQuotMap_surjective f hpq h,
        card_splitCycleQuotMap_domain f hpq h⟩)

/-- A dart outside the split `f`-cycle is carried unchanged by the split-cycle
quotient equivalence. -/
@[simp] theorem splitCycleQuotEquiv_mk_of_not_sameCycle (f : Perm α) {p q x : α}
    (hpq : p ≠ q) (h : f.SameCycle p q) (hx : ¬ f.SameCycle x p) :
    splitCycleQuotEquiv f hpq h
        (Quotient.mk (Equiv.Perm.SameCycle.setoid (Equiv.swap p q * f)) x) =
      Sum.inl ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid f) x, by
        intro hq
        exact hx (Quotient.eq''.mp hq)⟩ := by
  simp [splitCycleQuotEquiv, hx]

/-- The split-cycle quotient equivalence sends the side containing `p` to
`0 : Fin 2`. -/
@[simp] theorem splitCycleQuotEquiv_mk_left (f : Perm α) {p q : α}
    (hpq : p ≠ q) (h : f.SameCycle p q) :
    splitCycleQuotEquiv f hpq h
        (Quotient.mk (Equiv.Perm.SameCycle.setoid (Equiv.swap p q * f)) p) =
      Sum.inr (0 : Fin 2) := by
  simp [splitCycleQuotEquiv]

/-- The split-cycle quotient equivalence sends the side containing `q` to
`1 : Fin 2`. -/
@[simp] theorem splitCycleQuotEquiv_mk_right (f : Perm α) {p q : α}
    (hpq : p ≠ q) (h : f.SameCycle p q) :
    splitCycleQuotEquiv f hpq h
        (Quotient.mk (Equiv.Perm.SameCycle.setoid (Equiv.swap p q * f)) q) =
      Sum.inr (1 : Fin 2) := by
  simp [splitCycleQuotEquiv]

/-- An arbitrary representative in the split `f`-cycle lands on side `0` when
it remains in the post-split component containing `p`. -/
@[simp] theorem splitCycleQuotEquiv_mk_of_sameCycle_left
    (f : Perm α) {p q x : α} (hpq : p ≠ q) (h : f.SameCycle p q)
    (hx : f.SameCycle x p) (hleft : (Equiv.swap p q * f).SameCycle x p) :
    splitCycleQuotEquiv f hpq h
        (Quotient.mk (Equiv.Perm.SameCycle.setoid (Equiv.swap p q * f)) x) =
      Sum.inr (0 : Fin 2) := by
  simp [splitCycleQuotEquiv, splitCycleQuotMap, splitCycleQuotToFun, hx, hleft]

/-- An arbitrary representative in the split `f`-cycle lands on side `1` when
it is not in the post-split component containing `p`. -/
@[simp] theorem splitCycleQuotEquiv_mk_of_sameCycle_right
    (f : Perm α) {p q x : α} (hpq : p ≠ q) (h : f.SameCycle p q)
    (hx : f.SameCycle x p) (hright : ¬ (Equiv.swap p q * f).SameCycle x p) :
    splitCycleQuotEquiv f hpq h
        (Quotient.mk (Equiv.Perm.SameCycle.setoid (Equiv.swap p q * f)) x) =
      Sum.inr (1 : Fin 2) := by
  simp [splitCycleQuotEquiv, splitCycleQuotMap, splitCycleQuotToFun, hx, hright]

omit [DecidableEq α] in
/-- The minimal `f`-period of `p` is positive (every point of a `Fintype` perm is
periodic). -/
private lemma minimalPeriod_pos (f : Perm α) (x : α) : 0 < Function.minimalPeriod f x := by
  rw [Function.minimalPeriod_pos_iff_mem_periodicPts]
  exact ⟨orderOf f, orderOf_pos f, by show (f ^ orderOf f) x = x; rw [pow_orderOf_eq_one]; rfl⟩

omit [DecidableEq α] [Fintype α] in
/-- `(f ^ j) p = p` only at `j = 0` below the minimal period. -/
private lemma pow_ne_self_of_lt_minimalPeriod (f : Perm α) (p : α) {j : ℕ}
    (hj0 : j ≠ 0) (hjk : j < Function.minimalPeriod f p) : (f ^ j) p ≠ p := by
  have := Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod hj0 hjk
  rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow] at this
  exact this

open Relation in
/-- **Joining lemma.** If `p, q` are in *different* `f`-cycles (`p ≠ q`), then they
are in the *same* `(swap p q * f)`-cycle: following `p` along `g = swap p q * f`
traces the `f`-cycle of `p` and lands on `q` after one full period (the swap fires
exactly at the wrap-around). -/
theorem sameCycle_swap_mul_of_not_sameCycle (f : Perm α) {p q : α}
    (h : ¬ f.SameCycle p q) : (Equiv.swap p q * f).SameCycle p q := by
  set g := Equiv.swap p q * f with hgdef
  set k := Function.minimalPeriod f p with hk
  have hkpos : 0 < k := minimalPeriod_pos f p
  -- `(f ^ j) p ≠ q` for all `j` (different cycle)
  have hfjq : ∀ j : ℕ, (f ^ j) p ≠ q := by
    intro j hj; exact h ⟨j, hj⟩
  -- `(f ^ (j+1)) p = f ((f ^ j) p)`
  have hfstep : ∀ j : ℕ, (f ^ (j + 1)) p = f ((f ^ j) p) := by
    intro j; rw [pow_succ', Equiv.Perm.mul_apply]
  -- `(g ^ (j+1)) p = g ((g ^ j) p)`
  have hgstep : ∀ j : ℕ, (g ^ (j + 1)) p = g ((g ^ j) p) := by
    intro j; rw [pow_succ', Equiv.Perm.mul_apply]
  -- trace: `(g ^ j) p = (f ^ j) p` for `j < k`
  have htrace : ∀ j : ℕ, j < k → (g ^ j) p = (f ^ j) p := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ n ih =>
        intro hlt
        have hn : n < k := Nat.lt_of_succ_lt hlt
        rw [hgstep n, ih hn, hgdef, Equiv.Perm.mul_apply, ← hfstep n]
        -- swap fixes `(f^(n+1)) p` (it is ≠ p, ≠ q since 0 < n+1 < k)
        have hne_p : (f ^ (n + 1)) p ≠ p :=
          pow_ne_self_of_lt_minimalPeriod f p (Nat.succ_ne_zero n) hlt
        have hne_q : (f ^ (n + 1)) p ≠ q := hfjq (n + 1)
        rw [Equiv.swap_apply_of_ne_of_ne hne_p hne_q]
  -- final wrap-around step: `(g ^ k) p = q`
  have hfinal : (g ^ k) p = q := by
    obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
    rw [hm, hgstep m, htrace m (hm ▸ Nat.lt_succ_self m), hgdef, Equiv.Perm.mul_apply,
      ← hfstep m]
    -- `(f^(m+1)) p = (f^k) p = p`, then `swap p q p = q`
    have hwrap : (f ^ (m + 1)) p = p := by
      have hip := Function.iterate_minimalPeriod (f := (f : α → α)) (x := p)
      rw [Equiv.Perm.iterate_eq_pow, ← hk, hm] at hip
      exact hip
    rw [hwrap, Equiv.swap_apply_left]
  exact ⟨(k : ℤ), by rw [zpow_natCast]; exact hfinal⟩

/-- **Merge direction.** If `p, q` lie in *different* `f`-cycles then the orbit
count goes *down* by one: `orbitCount f = orbitCount (swap p q * f) + 1`. -/
theorem orbitCount_swap_mul_of_not_sameCycle (f : Perm α) {p q : α} (hpq : p ≠ q)
    (h : ¬ f.SameCycle p q) : orbitCount f = orbitCount (Equiv.swap p q * f) + 1 := by
  -- `g.SameCycle p q`, so the split direction applies to `g` (and `swap p q * g = f`)
  have hg : (Equiv.swap p q * f).SameCycle p q := sameCycle_swap_mul_of_not_sameCycle f h
  have := orbitCount_swap_mul_of_sameCycle (Equiv.swap p q * f) hpq hg
  rwa [← mul_assoc, Equiv.swap_mul_self, one_mul] at this

/-- **D1-B (exact, with direction).** For `p ≠ q`, multiplication by the
transposition `swap p q` changes the orbit count by exactly one: `+1` when `p, q`
share an `f`-cycle (a cycle *splits*), `−1` otherwise (two cycles *merge*). -/
theorem orbitCount_swap_mul (f : Perm α) {p q : α} (hpq : p ≠ q) :
    (f.SameCycle p q → orbitCount (Equiv.swap p q * f) = orbitCount f + 1) ∧
      (¬ f.SameCycle p q → orbitCount f = orbitCount (Equiv.swap p q * f) + 1) :=
  ⟨orbitCount_swap_mul_of_sameCycle f hpq, orbitCount_swap_mul_of_not_sameCycle f hpq⟩

/-! ### Which pairs are same-cycle after a *merge* transposition

In the merge case (`¬ f.SameCycle p q`), the cycle partition of `swap p q * f` is
exactly the `joinSetoid` — `f`'s partition with the `p`- and `q`-classes fused.
This is the converse refinement to `sameCycle_swap_mul_le_join`, and it lets the
D1-A splice read off the same-cycle relation in the spliced face/vertex
permutation. -/

open Relation in
/-- In the merge case, an `f`-cycle stays inside a `(swap p q * f)`-cycle: every
`f`-step is realized by `swap p q * f` up to the (now redundant) `p ~ q` link. -/
private lemma sameCycle_le_swap_mul_of_not_sameCycle (f : Perm α) {p q : α}
    (h : ¬ f.SameCycle p q) :
    Equiv.Perm.SameCycle.setoid f ≤ Equiv.Perm.SameCycle.setoid (Equiv.swap p q * f) := by
  set g := Equiv.swap p q * f with hg
  -- `g.SameCycle p q` (the merge fires)
  have hgpq : g.SameCycle p q := sameCycle_swap_mul_of_not_sameCycle f h
  intro x y hxy
  -- it suffices that `g` links every `z` to `f z`
  refine sameCycle_le_of_step (g := f) (E := Equiv.Perm.SameCycle.setoid g) ?_ hxy
  intro z
  -- `g.SameCycle z (g z)` always; and `g z = swap p q (f z)`
  have hstep : g.SameCycle z (g z) := Equiv.Perm.sameCycle_apply_right.mpr (SameCycle.refl _ _)
  have hgz : g z = Equiv.swap p q (f z) := rfl
  by_cases h1 : f z = p
  · -- g z = q ; want g.SameCycle z (f z) = g.SameCycle z p
    rw [h1]
    rw [hgz, h1, Equiv.swap_apply_left] at hstep
    -- z ~ q ~ p
    exact hstep.trans hgpq.symm
  · by_cases h2 : f z = q
    · rw [h2]
      rw [hgz, h2, Equiv.swap_apply_right] at hstep
      exact hstep.trans hgpq
    · -- swap fixes f z, so g z = f z
      rw [hgz, Equiv.swap_apply_of_ne_of_ne h1 h2] at hstep
      exact hstep

open Relation in
/-- **Merge same-cycle characterization.** When `p, q` are in different `f`-cycles,
the `(swap p q * f)`-partition is exactly `joinSetoid f p q`. -/
private lemma sameCycle_swap_mul_setoid_eq_join (f : Perm α) {p q : α}
    (h : ¬ f.SameCycle p q) :
    Equiv.Perm.SameCycle.setoid (Equiv.swap p q * f) = joinSetoid f p q := by
  refine le_antisymm (sameCycle_swap_mul_le_join f p q) ?_
  -- `joinSetoid` is generated by `SameCycle f` and the link `p ~ q`; both hold in
  -- `SameCycle (swap p q * f)`.
  refine Setoid.eqvGen_le (fun x y hxy => ?_)
  rcases hxy with hsc | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact sameCycle_le_swap_mul_of_not_sameCycle f h hsc
  · exact sameCycle_swap_mul_of_not_sameCycle f h
  · exact (sameCycle_swap_mul_of_not_sameCycle f h).symm

open Relation in
/-- **Merge same-cycle dichotomy (usable form).** When `p ≠ q` lie in different
`f`-cycles, two darts are `(swap p q * f)`-same-cycle iff they were `f`-same-cycle,
or one lies in the `p`-cycle and the other in the `q`-cycle. -/
theorem sameCycle_swap_mul_iff_of_not_sameCycle (f : Perm α) {p q : α}
    (h : ¬ f.SameCycle p q) {x y : α} :
    (Equiv.swap p q * f).SameCycle x y ↔
      (f.SameCycle x y ∨ (f.SameCycle x p ∧ f.SameCycle y q) ∨
        (f.SameCycle x q ∧ f.SameCycle y p)) := by
  -- `(swap p q * f).SameCycle x y` is defeq to `(SameCycle.setoid (swap p q * f)).r x y`.
  have hsetoid : (Equiv.swap p q * f).SameCycle x y ↔ (joinSetoid f p q).r x y := by
    rw [show (Equiv.swap p q * f).SameCycle x y
          ↔ (Equiv.Perm.SameCycle.setoid (Equiv.swap p q * f)).r x y from Iff.rfl,
        sameCycle_swap_mul_setoid_eq_join f h]
  rw [hsetoid]
  constructor
  · intro hxy; exact join_characterization f p q hxy
  · intro hxy
    rcases hxy with hsc | ⟨hxp, hyq⟩ | ⟨hxq, hyp⟩
    · exact EqvGen.rel _ _ (Or.inl hsc)
    · exact (joinSetoid f p q).trans' (EqvGen.rel _ _ (Or.inl hxp))
        ((joinSetoid f p q).trans' (link_le_join f p q)
          ((joinSetoid f p q).symm' (EqvGen.rel _ _ (Or.inl hyq))))
    · exact (joinSetoid f p q).trans' (EqvGen.rel _ _ (Or.inl hxq))
        ((joinSetoid f p q).trans' ((joinSetoid f p q).symm' (link_le_join f p q))
          ((joinSetoid f p q).symm' (EqvGen.rel _ _ (Or.inl hyp))))

#print axioms orbitCount_swap_mul
#print axioms sameCycle_swap_mul_iff_of_not_sameCycle
end CombinatorialMap.EdgeInsertion
