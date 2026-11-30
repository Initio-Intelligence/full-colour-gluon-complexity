import GluonHardness.RegularMultigraphMatching

namespace RegularMultigraphMatching
open Cslib.Algorithms.Lean.MaxFlow
variable {l r m : ℕ}

def chosen (S : Edges m) (e : Ends l r m) : Edges m :=
  let M := maximum S e
  S.filter fun k => e k∈M ∧ ∀ j∈S,e j=e k → k≤j

theorem sub (S : Edges m) (e : Ends l r m) : chosen S e ⊆ S := Finset.filter_subset ..

private theorem representative {S : Edges m} {e : Ends l r m} {p} (hp : p∈maximum S e)
    (hg : graph S e p=true) : ∃ k∈chosen S e,e k=p := by
  obtain ⟨a,ha,he⟩ := of_decide_eq_true hg
  let F := fiber S e p
  have hF : F.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,he⟩⟩
  let k := F.min' hF
  have hk : k∈F := Finset.min'_mem ..
  obtain ⟨hkS,hkP⟩ := Finset.mem_filter.mp hk
  refine ⟨k,Finset.mem_filter.mpr ⟨hkS,?_,?_⟩,hkP⟩
  · exact hkP ▸ hp
  · intro j hj h; exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hj,h.trans hkP⟩)

private theorem rep_unique {S : Edges m} {e : Ends l r m} {i j}
    (hi : i∈chosen S e) (hj : j∈chosen S e) (he : e i=e j) : i=j := by
  obtain ⟨hi,hM,hle⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,hN,hge⟩ := Finset.mem_filter.mp hj
  exact le_antisymm (hle _ hj he.symm) (hge _ hi he)

private theorem side {α : Type} [Fintype α] [DecidableEq α] {S : Edges m} {e : Ends l r m}
    (f : Fin l×Fin r → α) (v : α) (hm : IsMatching (graph S e) (maximum S e))
    (hall : (maximum S e).image f=Finset.univ) (hin : Set.InjOn f (maximum S e)) :
    (fiber (chosen S e) (fun k => f (e k)) v).card=1 := by
  have hv : v∈(maximum S e).image f := hall ▸ Finset.mem_univ _
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨k,hk,hp'⟩ := representative hp (hm.1 p hp)
  apply Finset.card_eq_one.mpr
  refine ⟨k,?_⟩; ext j; simp only [fiber,Finset.mem_filter,Finset.mem_singleton]
  constructor
  · rintro ⟨hj,he⟩
    exact rep_unique hj hk (hin (Finset.mem_filter.mp hj).2.1 hp he |>.trans hp'.symm)
  · rintro rfl; exact ⟨hk,congrArg f hp'⟩

theorem chosen_regular (S : Edges m) (e : Ends l r m) {d} (hd : 0<d) (h : Regular S e d) :
    Regular (chosen S e) e 1 := by
  obtain ⟨hm,hl,hr⟩ := perfect S e hd h
  constructor
  · intro v; apply side Prod.fst v hm hl
    intro ⟨u,w⟩ ha ⟨u',w'⟩ hb eq
    change u=u' at eq; subst u'; exact Prod.ext rfl (hm.2.1 u _ _ ha hb)
  · intro v; apply side Prod.snd v hm hr
    intro ⟨u,w⟩ ha ⟨u',w'⟩ hb eq
    change w=w' at eq; subst w'; exact Prod.ext (hm.2.2 _ _ w ha hb) rfl

private theorem residual_side {α : Type} [DecidableEq α] (S T : Edges m) (h : T⊆S) (f : Fin m → α) (v : α) :
    (fiber (S\T) f v).card = (fiber S f v).card-(fiber T f v).card := by
  have he : fiber (S\T) f v=fiber S f v\fiber T f v := by ext k; simp [fiber]; tauto
  rw [he]; exact Finset.card_sdiff_of_subset (show fiber T f v ⊆ fiber S f v from Finset.filter_subset_filter _ h)

theorem remove_regular (S : Edges m) (e : Ends l r m) {d} (h : Regular S e (d+1)) :
    Regular (S\chosen S e) e d := by
  obtain ⟨hl,hr⟩ := chosen_regular S e (by omega : 0<d+1) h
  exact ⟨fun v => by rw [residual_side _ _ (sub _ _) _,h.1,hl]; omega,
    fun v => by rw [residual_side _ _ (sub _ _) _,h.2,hr]; omega⟩

def color (S : Edges m) (e : Ends l r m) : Fin m → Fin 3 :=
  let A := chosen S e
  let B := chosen (S\A) e
  fun k => if k∈A then 0 else if k∈B then 1 else 2

theorem proper (S : Edges m) (e : Ends l r m) (hc : Regular S e 3) :
    ∀ a : Fin 3,Regular (S.filter fun k => color S e k=a) e 1 := by
  let A := chosen S e
  let R := S\A
  let B := chosen R e
  have hA : Regular A e 1 := chosen_regular S e (by decide : 0<3) hc
  have hR : Regular R e 2 := remove_regular S e (d:=2) hc
  have hB : Regular B e 1 := chosen_regular R e (by decide : 0<2) hR
  have hC : Regular (R\B) e 1 := remove_regular R e (d:=1) hR
  have hAS : A⊆S := sub _ _
  have hBR : B⊆R := sub _ _
  have cc (k : Fin m) : color S e k=if k∈A then 0 else if k∈B then 1 else 2 := rfl
  intro a; fin_cases a
  · convert hA using 1
    ext k; simp only [Finset.mem_filter,cc]; by_cases ha : k∈A
    · simp [ha,hAS ha]
    · by_cases hb : k∈B <;> simp [ha,hb]
  · convert hB using 1
    ext k; simp only [Finset.mem_filter,cc]; by_cases hb : k∈B
    · have hr := Finset.mem_sdiff.mp (hBR hb)
      simp [hr.1,hr.2,hb]
    · by_cases ha : k∈A <;> simp [ha,hb]
  · convert hC using 1
    ext k; simp only [Finset.mem_filter,cc,R,Finset.mem_sdiff]
    by_cases ha : k∈A <;> by_cases hb : k∈B <;> simp [ha,hb]

end RegularMultigraphMatching
