import GluonHardness.TransformGateBounds

/-! Whole-table coordinate passes. Each pass reads the old table and writes
one dense output buffer. The forward and reversed subtractive passes follow the operation order of
the recursive transforms for arbitrary scalar addition and subtraction. -/
namespace ColoredCoordinatePasses
open ColoredArrayConvolution ColoredTransformTable
variable {q n : ℕ} {R : Type}
abbrev Dense (R : Type) (q n : ℕ) := Word q n → R

def pass (f : R → R → R) (i : Fin n) (A : Dense R q n) (x : Word q n) : R :=
  match x i with
  | none => A x
  | some _ => f (A x) (A (Function.update x i none))

def order : (n : ℕ) → List (Fin n)
  | 0 => []
  | k+1 => (order k).map Fin.succ ++ [0]

theorem order_length (n : ℕ) : (order n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [order,ih]

def loop (f : R → R → R) (s : List (Fin n)) (A : Dense R q n) : Dense R q n :=
  s.foldl (fun a i => pass f i a) A

private theorem update_tail (x : Word q n) (b : Option (Fin q)) (i : Fin n) :
    Function.update (Fin.cons b x : Word q (n+1)) i.succ none = (Fin.cons b (Function.update x i none) : Word q (n+1)) := by
  rw [Fin.cons_update]

private theorem restrict_pass (f : R → R → R) (A : Dense R q (n+1)) (b : Option (Fin q)) (i : Fin n) :
    (fun x => pass f i.succ A (Fin.cons b x)) = pass f i (fun x => A (Fin.cons b x)) := by
  funext x
  simp only [pass,Fin.cons_succ,update_tail]

private theorem restrict_loop (f : R → R → R) (s : List (Fin n))
    (A : Dense R q (n+1)) (b : Option (Fin q)) :
    (fun x => loop f (s.map Fin.succ) A (Fin.cons b x)) = loop f s (fun x => A (Fin.cons b x)) := by
  induction s generalizing A with
  | nil => rfl
  | cons i s ih =>
    change (fun x => loop f (s.map Fin.succ) (pass f i.succ A) (Fin.cons b x)) =
      loop f s (pass f i (fun x => A (Fin.cons b x)))
    rw [ih,restrict_pass]

private theorem clear_head (x : Word q n) (b : Option (Fin q)) :
    Function.update (Fin.cons b x : Word q (n+1)) 0 none=(Fin.cons none x : Word q (n+1)) := by
  funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp [Function.update_of_ne]

theorem forward [Add R] (n : ℕ) (a : Table R q n) :
    loop (·+·) (order n) (read n a) = read n (zeta n a).result := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    obtain ⟨⟨b,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Option (Fin q))).surjective x
    change loop _ (order (n+1)) _ (Fin.cons b y)=read (n+1) _ (Fin.cons b y)
    have he : loop (·+·) (order (n+1)) (read (n+1) a) =
        pass (·+·) 0 (loop (·+·) ((order n).map Fin.succ) (read (n+1) a)) := by
      simp [order,loop,List.foldl_append]
    have hv (b : Option (Fin q)) := congrFun (restrict_loop (·+·) (order n) (read (n+1) a) b) y
    have hz := hv none
    change loop _ _ (read (n+1) a) (Fin.cons none y) = loop _ _ (read n a.1) y at hz
    cases b with
    | none =>
      rw [he]; simp only [pass,Fin.cons_zero]
      rw [hz]
      exact congrFun (ih a.1) y
    | some j =>
      have hh := hv (some j)
      change loop _ _ (read (n+1) a) (Fin.cons (some j) y) = loop _ _ (read n (a.2.get j)) y at hh
      rw [he]; simp only [pass,Fin.cons_zero,clear_head]
      rw [hz,hh]
      change _ = read n ((zeta (n+1) a).result.2.get j) y
      rw [TransformGateBounds.zbranch,read_zip,ih,ih]

theorem backward [Sub R] (n : ℕ) (a : Table R q n) :
    loop (·-·) (order n).reverse (read n a)=read n (invert n a).result := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    obtain ⟨⟨b,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Option (Fin q))).surjective x
    have he : loop (·-·) (order (n+1)).reverse (read (n+1) a) =
        loop (·-·) ((order n).reverse.map Fin.succ) (pass (·-·) 0 (read (n+1) a)) := by
      simp [order,loop,List.map_reverse]
    change loop _ _ _ (Fin.cons b y)=read (n+1) _ (Fin.cons b y)
    rw [he]
    have h := congrFun (restrict_loop (·-·) (order n).reverse (pass (·-·) 0 (read (n+1) a)) b) y
    rw [h]
    cases b with
    | none =>
      change loop _ _ (read n a.1) y = read n (invert n a.1).result y
      rw [ih]
    | some j =>
      have heq : (fun t => pass (·-·) 0 (read (n+1) a) (Fin.cons (some j) t)) =
          read n (zip (·-·) n (a.2.get j) a.1).result := by
        funext t; simp only [pass,Fin.cons_zero,clear_head,read_zip]; rfl
      rw [heq,ih]
      change _ = read n ((invert (n+1) a).result.2.get j) y
      rw [TransformGateBounds.ibranch]

end ColoredCoordinatePasses
