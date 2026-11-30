import GluonHardness.FlatPreparedCells
import GluonHardness.FlatPassSchedule

noncomputable section
namespace Color.FlatRankSchedule
open Turing.MultiTapeTM RankTableStack FlatPreparedCells SeparableTreeVertices
set_option maxHeartbeats 1500000
attribute [local irreducible] numeratorTerm
abbrev Item := (ℕ×ℕ)×Key
abbrev itemEnc := encPair (encPair encUnary encUnary) (encFinite Key)
abbrev seqEnc := encList itemEnc
def emit : Cmd → Item
  | .push i => ((0,0),key i)
  | .apply .add => ((1,0),default)
  | .apply .mul => ((2,0),default)
  | .apply .conv => ((3,0),default)
  | .apply (.select k) => ((4,k),default)

def decode (i : Item) : Cmd :=
  match i.1.1 with
  | 0 => .push (input i.2) | 1 => .apply .add | 2 => .apply .mul
  | 3 => .apply .conv | _ => .apply (.select i.1.2)

theorem decode_emit (c : Cmd) : decode (emit c)=c := by
  cases c with
  | push i => simp [emit,decode,input_key]
  | apply op => cases op <;> rfl

def numerator (o : Component) := (compile (numeratorTerm o)).map emit
def update (o : Component) (k : ℕ) :=
  emit (.push .propagator)::(numerator o ++ [emit (.apply .mul),emit (.push (.current o)),emit (.apply (.select k))])

theorem update_code (o : Component) (k : ℕ) : update o k=(compile (updateTerm o k)).map emit := by
  have wrap (t : Term) :
      (compile (Term.apply (.select k) (mul (.input .propagator) t) (current o))).map emit =
      emit (.push .propagator)::((compile t).map emit ++
        [emit (.apply .mul),emit (.push (.current o)),emit (.apply (.select k))]) := by
    simp only [mul,current,compile,List.cons_append,List.nil_append,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc]
  exact (wrap _).symm

abbrev selectEnc := encPair (encFinite Component) (encPair encBool encUnary)
def commands (x : Component×(Bool×ℕ)) := if x.2.1 then numerator x.1 else update x.1 x.2.2

theorem commands_time : ComputableInPolyTime commands selectEnc seqEnc := by
  have h (o : Component) : ComputableInPolyTime (fun x : Component×(Bool×ℕ) =>
      if x.2.1 then numerator o else update o x.2.2) selectEnc seqEnc := by
    have hk : ComputableInPolyTime (fun x : Component×(Bool×ℕ) => emit (.apply (.select x.2.2))) selectEnc itemEnc := by
      simp only [emit]; fun_prop
    unfold update; fun_prop
  exact ComputableInPolyTime.finite_cases (ComputableInPolyTime.fst (encFinite Component) (encPair encBool encUnary))
    (branch:=fun o x => if x.2.1 then numerator o else update o x.2.2) h

theorem commands_exact (o : Component) (final : Bool) (k : ℕ) :
    (commands (o,final,k)).map decode=compile (if final then numeratorTerm o else updateTerm o k) := by
  cases final <;> simp [commands,numerator,update_code,List.map_map,Function.comp_def,decode_emit]

end Color.FlatRankSchedule
