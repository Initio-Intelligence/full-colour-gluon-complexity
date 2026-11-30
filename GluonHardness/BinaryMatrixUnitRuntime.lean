import GluonHardness.BinaryMatrixUnitEvaluator

namespace BinaryMatrixUnitEvaluator
open Turing.MultiTapeTM BinaryGaussianArithmetic

@[fun_prop] private theorem minus_comp {α : Type} {E : α ↪ List Bool}
    {x : α → G} {y : α → G}
    (hx : ComputableInPolyTime x E enc)
    (hy : ComputableInPolyTime y E enc) :
    ComputableInPolyTime (fun p => minus (x p) (y p)) E enc := by
  have h := minus_time.comp (hx.prod hy)
  exact h

@[fun_prop] private theorem times_comp {α : Type} {E : α ↪ List Bool}
    {x : α → G} {y : α → G}
    (hx : ComputableInPolyTime x E enc)
    (hy : ComputableInPolyTime y E enc) :
    ComputableInPolyTime (fun p => times (x p) (y p)) E enc := by
  have h := times_time.comp (hx.prod hy)
  exact h

@[fun_prop] theorem leg_time : ComputableInPolyTime (fun p : Input×ℕ => leg p.1 p.2)
    (un inputEnc) legEnc := by unfold leg; fun_prop
@[fun_prop] private theorem leg_comp {α : Type} {E : α ↪ List Bool}
    {s : α → Input} {i : α → ℕ}
    (hs : ComputableInPolyTime s E inputEnc)
    (hi : ComputableInPolyTime i E encUnary) :
    ComputableInPolyTime (fun p => leg (s p) (i p)) E legEnc := by
  have h := leg_time.comp (hs.prod hi)
  exact h

@[fun_prop] theorem neg_time : ComputableInPolyTime neg enc enc := by unfold neg; fun_prop
@[fun_prop] theorem point_time : ComputableInPolyTime pnt encUnary enc := by unfold pnt; fun_prop
@[fun_prop] theorem diff_time : ComputableInPolyTime (fun p : (Input×ℕ)×ℕ => diff p.1.1 p.1.2 p.2)
    (un (un inputEnc)) enc := by unfold diff; fun_prop
@[fun_prop] private theorem diff_comp {α : Type} {E : α ↪ List Bool}
    {s : α → Input} {i : α → ℕ} {j : α → ℕ}
    (hs : ComputableInPolyTime s E inputEnc)
    (hi : ComputableInPolyTime i E encUnary)
    (hj : ComputableInPolyTime j E encUnary) :
    ComputableInPolyTime (fun p => diff (s p) (i p) (j p)) E enc := by
  have h := diff_time.comp ((hs.prod hi).prod hj)
  exact h

@[fun_prop] theorem gap_time : ComputableInPolyTime (fun p : ((Input×G)×ℕ)×ℕ => gap p.1.1.1 p.1.1.2 p.1.2 p.2)
    (un (un (withG inputEnc))) enc := by unfold gap; fun_prop
@[fun_prop] private theorem gap_comp {α : Type} {E : α ↪ List Bool}
    {s : α → Input} {d : α → G} {i : α → ℕ} {j : α → ℕ}
    (hs : ComputableInPolyTime s E inputEnc)
    (hd : ComputableInPolyTime d E enc)
    (hi : ComputableInPolyTime i E encUnary)
    (hj : ComputableInPolyTime j E encUnary) :
    ComputableInPolyTime (fun p => gap (s p) (d p) (i p) (j p)) E enc := by
  have h := gap_time.comp (((hs.prod hd).prod hi).prod hj)
  exact h

@[fun_prop] theorem kernel_time : ComputableInPolyTime (fun p : ((Input×G)×ℕ)×ℕ => kernel p.1.1.1 p.1.1.2 p.1.2 p.2)
    (un (un (withG inputEnc))) enc := by unfold kernel; fun_prop
@[fun_prop] private theorem kernel_comp {α : Type} {E : α ↪ List Bool}
    {s : α → Input} {d : α → G} {i : α → ℕ} {j : α → ℕ}
    (hs : ComputableInPolyTime s E inputEnc)
    (hd : ComputableInPolyTime d E enc)
    (hi : ComputableInPolyTime i E encUnary)
    (hj : ComputableInPolyTime j E encUnary) :
    ComputableInPolyTime (fun p => kernel (s p) (d p) (i p) (j p)) E enc := by
  have h := kernel_time.comp (((hs.prod hd).prod hi).prod hj)
  exact h

@[fun_prop] theorem left_time : ComputableInPolyTime (fun p : (Input×G)×ℕ => left p.1.1 p.1.2 p.2)
    (un (withG inputEnc)) enc := by unfold left pr; fun_prop
@[fun_prop] private theorem left_comp {α : Type} {E : α ↪ List Bool}
    {s : α → Input} {d : α → G} {i : α → ℕ}
    (hs : ComputableInPolyTime s E inputEnc)
    (hd : ComputableInPolyTime d E enc)
    (hi : ComputableInPolyTime i E encUnary) :
    ComputableInPolyTime (fun p => left (s p) (d p) (i p)) E enc := by
  have h := left_time.comp ((hs.prod hd).prod hi)
  exact h

@[fun_prop] theorem right_time : ComputableInPolyTime (fun p : (Input×G)×ℕ => right p.1.1 p.1.2 p.2)
    (un (withG inputEnc)) enc := by unfold right pr; fun_prop
@[fun_prop] private theorem right_comp {α : Type} {E : α ↪ List Bool}
    {s : α → Input} {d : α → G} {i : α → ℕ}
    (hs : ComputableInPolyTime s E inputEnc)
    (hd : ComputableInPolyTime d E enc)
    (hi : ComputableInPolyTime i E encUnary) :
    ComputableInPolyTime (fun p => right (s p) (d p) (i p)) E enc := by
  have h := right_time.comp ((hs.prod hd).prod hi)
  exact h

@[fun_prop] theorem correction_time : ComputableInPolyTime (fun p : (((Input×G)×ℕ)×ℕ)×ℕ =>
    correction p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) (un (un (un (withG inputEnc)))) enc := by
  unfold correction; fun_prop
@[fun_prop] private theorem correction_comp {α : Type} {E : α ↪ List Bool}
    {s : α → Input} {d : α → G} {r : α → ℕ} {i : α → ℕ} {j : α → ℕ}
    (hs : ComputableInPolyTime s E inputEnc)
    (hd : ComputableInPolyTime d E enc)
    (hr : ComputableInPolyTime r E encUnary)
    (hi : ComputableInPolyTime i E encUnary)
    (hj : ComputableInPolyTime j E encUnary) :
    ComputableInPolyTime (fun p => correction (s p) (d p) (r p) (i p) (j p)) E enc := by
  have h := correction_time.comp ((((hs.prod hd).prod hr).prod hi).prod hj)
  exact h

@[fun_prop] private theorem mat_comp {α : Type} {E : α ↪ List Bool} {n : α → ℕ} {f : α → ℕ → ℕ → G}
    (hn : ComputableInPolyTime n E encUnary)
    (hf : ComputableInPolyTime (fun p : (α×ℕ)×ℕ => f p.1.1 p.1.2 p.2) (un (un E)) enc) :
    ComputableInPolyTime (fun p => mat (n p) (f p)) E GaussianRationalDeterminant.encoding := by
  unfold mat
  apply ComputableInPolyTime.mapWithInput (encA := encUnary)
  · fun_prop
  · apply ComputableInPolyTime.mapWithInput (encA := encUnary)
    · fun_prop
    · exact hf

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem sample_time : ComputableInPolyTime (fun p : (Input×G)×ℕ => sample p.1.1 p.1.2 p.2)
    (un (withG inputEnc)) enc := by unfold sample; fun_prop
@[fun_prop] private theorem sample_comp {α : Type} {E : α ↪ List Bool}
    {s : α → Input} {d : α → G} {r : α → ℕ}
    (hs : ComputableInPolyTime s E inputEnc)
    (hd : ComputableInPolyTime d E enc)
    (hr : ComputableInPolyTime r E encUnary) :
    ComputableInPolyTime (fun p => sample (s p) (d p) (r p)) E enc := by
  have h := sample_time.comp ((hs.prod hd).prod hr)
  exact h

@[fun_prop] theorem qval_time : ComputableInPolyTime (fun p : Input×G => qval p.1 p.2)
    (withG inputEnc) enc := by unfold qval pr; fun_prop
@[fun_prop] private theorem qval_comp {α : Type} {E : α ↪ List Bool}
    {s : α → Input} {d : α → G}
    (hs : ComputableInPolyTime s E inputEnc)
    (hd : ComputableInPolyTime d E enc) :
    ComputableInPolyTime (fun p => qval (s p) (d p)) E enc := by
  have h := qval_time.comp (hs.prod hd)
  exact h

@[fun_prop] theorem eligible_time : ComputableInPolyTime (fun p : Input×ℕ => eligible p.1 p.2)
    (un inputEnc) encBool := by
  have he (u : G) : decide (u.1≠(0,0)) = !((u.1.1 == 0) && (u.1.2 == 0)) := by
    by_cases hr : u.1.1=0 <;> by_cases hi : u.1.2=0 <;> simp [Prod.ext_iff,hr,hi]
  unfold eligible
  simp_rw [he]
  fun_prop
@[fun_prop] theorem nodes_time : ComputableInPolyTime nodes inputEnc (encList encUnary) := by unfold nodes; fun_prop
@[fun_prop] theorem weight_time : ComputableInPolyTime (fun p : List ℕ×ℕ => weight p.1 p.2)
    (un (encList encUnary)) enc := by unfold weight; fun_prop
@[fun_prop] private theorem weight_comp {α : Type} {E : α ↪ List Bool}
    {l : α → List ℕ} {t : α → ℕ}
    (hl : ComputableInPolyTime l E (encList encUnary))
    (ht : ComputableInPolyTime t E encUnary) :
    ComputableInPolyTime (fun p => weight (l p) (t p)) E enc := by
  have h := weight_time.comp (hl.prod ht)
  exact h

@[fun_prop] theorem balanced_time : ComputableInPolyTime (fun p : Input×ℕ => balanced p.1 p.2)
    (un inputEnc) encBool := by unfold balanced; fun_prop
@[fun_prop] private theorem balanced_comp {α : Type} {E : α ↪ List Bool}
    {s : α → Input} {i : α → ℕ}
    (hs : ComputableInPolyTime s E inputEnc)
    (hi : ComputableInPolyTime i E encUnary) :
    ComputableInPolyTime (fun p => balanced (s p) (i p)) E encBool := by
  have h := balanced_time.comp (hs.prod hi)
  exact h

theorem polytime : ComputableInPolyTime (fun p : (Input×ℕ)×ℕ => run p.1.1 p.1.2 p.2)
    (un (un inputEnc)) enc := by unfold run; fun_prop

end BinaryMatrixUnitEvaluator
