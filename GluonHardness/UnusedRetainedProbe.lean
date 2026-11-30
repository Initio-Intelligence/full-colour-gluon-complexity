import GluonHardness.CoupledPrescribedMaps

noncomputable section
namespace Color.UnusedRetainedProbe
open DipoleWordBounds DepolarizationMixing DipoleDuality RetainedGrowth RetainedWordTrace
open CoupledPrescribedMaps SpectatorTrace AngularCurrentLimit

def insert {r : ℕ} (s : Fin (r+1)) : StateConfiguration r × ColorIndex ≃ StateConfiguration (r+1) :=
  (Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => ColorIndex) s)

@[simp] theorem active {r} (s : Fin (r+1)) (x : StateConfiguration r) (b : ColorIndex) (i : Fin r) :
    insert s (x,b) (s.succAbove i)=x i := by simp [insert]
@[simp] theorem spectator {r} (s : Fin (r+1)) (x : StateConfiguration r) (b : ColorIndex) :
    insert s (x,b) s=b := by simp [insert]

theorem charge {r} (s : Fin (r+1)) (i : Fin r) (a : ColorIndex) :
    (localAdjoint (s.succAbove i) a).submatrix (insert s) (insert s)=
      liftMatrix (localAdjoint i a) := by
  ext ⟨x,b⟩ ⟨y,c⟩
  have he : (∀ j,j≠s.succAbove i → insert s (x,b) j=insert s (y,c) j) ↔
      b=c ∧ ∀ j,j≠i → x j=y j := by
    constructor
    · intro h
      refine ⟨by simpa using h s (Fin.succAbove_ne _ _).symm,?_⟩
      intro j hj
      simpa using h (s.succAbove j) (s.succAbove_right_injective.ne hj)
    · rintro ⟨rfl,h⟩ j hj
      by_cases hs : j=s
      · subst j; simp
      · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hs
        simpa using h k (fun hk => hj (congrArg _ hk))
  simp only [localAdjoint,Matrix.submatrix_apply,he,active,liftMatrix]
  by_cases h : b=c <;> simp [h]

def discard {r} (s : Fin (r+1)) (ρ : StateMatrix (r+1)) : StateMatrix r :=
  traceOut (ρ.submatrix (insert s) (insert s))

theorem trace {r} (s : Fin (r+1)) (ρ : StateMatrix (r+1)) : Matrix.trace (discard s ρ)=Matrix.trace ρ := by
  rw [discard,traceOut_trace]; exact (insert s).sum_comp (fun i => ρ i i)

theorem last {r} (ρ : StateMatrix (r+1)) : discard (Fin.last r) ρ=traceLast r ρ := by
  simp [discard,insert,traceLast,splitMatrix,configurationSuccEquiv]

theorem sub_mul {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (A B : Matrix κ κ ℂ) :
    (A*B).submatrix e e=A.submatrix e e*B.submatrix e e := by
  ext i j; exact (e.sum_comp (fun k => A (e i) k*B k (e j))).symm

theorem cross {r} (s : Fin (r+1)) (i j : Fin r) (a b : ColorIndex) (ρ : StateMatrix (r+1)) :
    discard s (localAdjoint (s.succAbove i) a*ρ*localAdjoint (s.succAbove j) b)=
      localAdjoint i a*discard s ρ*localAdjoint j b := by
  simp only [discard,sub_mul,charge,traceOut_supported]

theorem insert_append {r} (s : Fin (r+1)) (x : StateConfiguration r) (b a : ColorIndex) :
    insert s.castSucc (configurationSuccEquiv r (x,a),b) =
      configurationSuccEquiv (r+1) (insert s (x,b),a) := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · have hf : s.castSucc.succAbove (Fin.last r)=Fin.last (r+1) := by
      rw [Fin.succAbove_castSucc_of_le _ _ (Fin.le_last _)]; rfl
    rw [←hf,active,configurationSuccEquiv_fresh,hf,configurationSuccEquiv_fresh]
  · rw [configurationSuccEquiv_old]
    by_cases h : k=s
    · subst k; simp
    · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq h
      rw [←Fin.castSucc_succAbove_castSucc,active,configurationSuccEquiv_old,active]

theorem commutes {r} (s : Fin (r+1)) (i j : Fin r) (ρ : StateMatrix (r+1)) :
    discard s.castSucc (retainedSelected (s.succAbove i) (s.succAbove j) ρ)=
      retainedSelected i j (discard s ρ) := by
  ext X Y
  obtain ⟨⟨x,a⟩,rfl⟩ := (configurationSuccEquiv r).surjective X
  obtain ⟨⟨y,b⟩,rfl⟩ := (configurationSuccEquiv r).surjective Y
  unfold discard traceOut
  simp only [Matrix.submatrix_apply,insert_append,retainedSelected,Equiv.symm_apply_apply,
    emissionDensity,Matrix.add_apply,Finset.sum_add_distrib]
  exact congrArg₂ (·+·) (congrFun (congrFun (cross s i j a b ρ) x) y)
    (congrFun (congrFun (cross s j i a b ρ) x) y)

theorem discard_smul {r} (s : Fin (r+1)) (z : ℂ) (ρ : StateMatrix (r+1)) :
    discard s (z • ρ)=z • discard s ρ := by
  ext x y; simp [discard,traceOut,Finset.mul_sum]

theorem emit_commutes {r} (s : Fin (r+1)) (g : ℝ) (i j : Fin r) (ρ : StateMatrix (r+1)) :
    discard s.castSucc (emit g (s.succAbove i) (s.succAbove j) ρ)=emit g i j (discard s ρ) := by
  rw [emit,discard_smul,commutes]; rfl

/-- A continuation may select any active site, including a child emitted during the continuation. -/
inductive Future : ℕ → Type
  | stop {r} : Future r
  | step {r} (i j : Fin r) (tail : Future (r+1)) : Future r

def evaluate (g : ℝ) : {r : ℕ} → Future r → StateMatrix r → ℂ
  | _,.stop,ρ => Matrix.trace ρ
  | _,.step i j tail,ρ => evaluate g tail (emit g i j ρ)

def avoid : {r : ℕ} → (s : Fin (r+1)) → Future r → Future (r+1)
  | _,_,.stop => .stop
  | _,s,.step i j tail => .step (s.succAbove i) (s.succAbove j) (avoid s.castSucc tail)

theorem future_trace (g : ℝ) {r} (w : Future r) (s : Fin (r+1)) (ρ : StateMatrix (r+1)) :
    evaluate g (avoid s w) ρ=evaluate g w (discard s ρ) := by
  induction w with
  | stop => exact (trace s ρ).symm
  | step i j tail ih =>
    simp only [avoid,evaluate]; rw [ih,emit_commutes]

theorem unused_probe (g : ℝ) {r} (i j : Fin r) (w : Future r) (ρ : StateMatrix r) :
    evaluate g (avoid (Fin.last r) w) (emit g i j ρ)=evaluate g w (factor g • dipoleMap i j ρ) := by
  rw [future_trace,last,emit_trace]

end Color.UnusedRetainedProbe
