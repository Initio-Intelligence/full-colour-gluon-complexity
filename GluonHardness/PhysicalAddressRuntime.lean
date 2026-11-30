import GluonHardness.PhysicalRadixAddress

namespace Color.PhysicalRadixAddress
open Turing.MultiTapeTM
set_option maxHeartbeats 1000000

@[fun_prop] theorem digit_time {α : Type} {E : α ↪ List Bool} {a i : α → ℕ}
    (ha : ComputableInPolyTime a E encNat) (hi : ComputableInPolyTime i E encUnary) :
    ComputableInPolyTime (fun x => atDigit (a x) (i x)) E encNat := by
  apply ComputableInPolyTime.of_tidy
  have h := ha.tidy
  have j := hi.tidy
  unfold atDigit; fun_prop

@[fun_prop] theorem erase_time {α : Type} {E : α ↪ List Bool} {a i : α → ℕ}
    (ha : ComputableInPolyTime a E encNat) (hi : ComputableInPolyTime i E encUnary) :
    ComputableInPolyTime (fun x => erase (a x) (i x)) E encNat := by
  have h := digit_time ha hi
  unfold erase; fun_prop

theorem rank_time : ComputableInPolyTime (fun t : ℕ×ℕ => rank t.1 t.2) (encPair encUnary encNat) encUnary := by
  unfold rank
  have hf : ComputableInPolyTime (fun t : ℕ×ℕ => (List.range t.1).filter (fun i => atDigit t.2 i≠0))
      (encPair encUnary encNat) (encList encUnary) := by
    apply ComputableInPolyTime.filterWithInput (encA:=encUnary)
    · fun_prop
    · have h := digit_time (show ComputableInPolyTime (fun t : (ℕ×ℕ)×ℕ => t.1.2)
          (encPair (encPair encUnary encNat) encUnary) encNat by fun_prop)
        (show ComputableInPolyTime (fun t : (ℕ×ℕ)×ℕ => t.2)
          (encPair (encPair encUnary encNat) encUnary) encUnary by fun_prop)
      exact .of_tidy (ComputableTidilyInPolyTime.decide_ne h.tidy (.const 0))
  fun_prop

end Color.PhysicalRadixAddress
