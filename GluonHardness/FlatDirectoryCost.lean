import GluonHardness.CertifiedFlatPhysicalEvaluation

noncomputable section
namespace Color.FlatDirectoryCost
open Turing.MultiTapeTM FlatExecutableEvaluation FlatPreparedCells FlatInputTables FlatRegisterCosts
open FlatControllerBudget CertifiedFlatPhysicalEvaluation FlatLiveStorage FlatNativeRoutines
open RankTableStack SeparableTreeVertices BinaryScatteringPreparation
variable {n b B : ℕ}
attribute [local irreducible] FlatInputTables.blocks RankTableStack.sizeLimit

/-- Charge one bit scan of both keys, a link and the block address.
A matching key returns the resident block by address. -/
def find (i : Input) : Memory n b B → BlockWord n b B × ℕ
  | [] => (Vector.replicate _ 0,0)
  | (j,v)::rest =>
    let c := ((encFinite Key) (key i)).length+((encFinite Key) j).length+stride n b B+1
    if key i=j then (v,c) else
      let w := find i rest
      (w.1,c+w.2)

theorem find_value (i : Input) (mem : Memory n b B) : (find i mem).1=fetch i mem := by
  induction mem with
  | nil => rfl
  | cons entry rest ih => rcases entry with ⟨j,v⟩; simp only [find,fetch]; split <;> simp only [ih]

theorem find_time (i : Input) (mem : Memory n b B) : (find i mem).2≤mem.length*(4*(stride n b B+1)) := by
  have hm : Nat.card Key≤stride n b B := by unfold stride; omega
  induction mem with
  | nil => simp only [find,List.length_nil,Nat.zero_mul,le_refl]
  | cons entry rest ih =>
    rcases entry with ⟨j,v⟩
    have ha := length_encFinite_lt (key i); have hb := length_encFinite_lt j
    simp only [List.length_cons,find,Nat.succ_mul rest.length]
    split <;> dsimp only <;> omega

theorem resident_lookup (T : ℕ → ℕ) (p : Momenta) (n b B : ℕ) (i : Input) :
    (find i (store p n b B)).1=block p n b B i ∧
      (find i (store p n b B)).2≤routing T n b B := by
  refine ⟨(find_value ..).trans (fetch_store ..),?_⟩
  have h := find_time i (store p n b B)
  simp only [store,List.length_map] at h
  have hd : blocks.length≤stride n b B+1 := by unfold stride; omega
  apply h.trans
  unfold routing
  rw [Nat.mul_comm blocks.length]
  have H : 4*(stride n b B+1)*(stride n b B+1)≤
      (T (selectSize n)+selectSize n+4*(stride n b B+1))*(stride n b B+1) := by gcongr; omega
  exact (Nat.mul_le_mul_left _ hd).trans (H.trans (by omega))

/-- Actual clocks and encoded output lengths when generating the instruction
stream and every component program used by the driver. -/
def generation (tPass tCommand : ℕ → ℕ) (n : ℕ) :=
  tPass n+(FlatPassSchedule.listEnc (FlatPassSchedule.code n)).length+
    ∑ j : Fin (n-3+1), ∑ o : Component,
      let q := (o,decide (j.val=n-3),j.val+2)
      tCommand (FlatRankSchedule.selectEnc q).length+(FlatRankSchedule.seqEnc (FlatRankSchedule.commands q)).length

theorem setup_cost {g : ℚ} {T : ℕ → ℕ} (hm : Monotone T) (h : ∀ i, Supports T (routine g i)) :
    ∃ t s u v : ℕ → ℕ,
      ComputableInTimeAndSpaceOfLength FlatPassSchedule.code encUnary FlatPassSchedule.listEnc t s ∧
      ComputableInTimeAndSpaceOfLength FlatRankSchedule.commands FlatRankSchedule.selectEnc FlatRankSchedule.seqEnc u v ∧
      ∀ n,generation t u n≤setup T n := by
  obtain ⟨t,s,hp,hpt,_⟩ := h .passes
  obtain ⟨u,v,hc,hct,_⟩ := h .commands
  refine ⟨t,s,u,v,hp,hc,?_⟩; intro n
  have hj (j : Fin (n-3+1)) : j.val+2≤n+2 := by have := j.isLt; omega
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun (j : Fin (n-3+1)) _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun (o : Component) _ =>
      Nat.add_le_add (((hct _).1).trans (hm (select_size (hj j) o (decide (j.val=n-3)))))
        (component_size hm (h .commands) (hj j) o (decide (j.val=n-3)))))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    show Fintype.card Component=32 by decide] at H
  apply (Nat.add_le_add (Nat.add_le_add (hpt n).1 (pass_size n)) H).trans
  unfold setup
  apply Nat.add_le_add_left
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 32 (by omega))

end Color.FlatDirectoryCost
