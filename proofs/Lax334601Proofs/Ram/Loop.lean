import Lax334601Proofs.Ram.Arithmetic

namespace Lax334601Proofs.Machine
open Lax808846.Ram Lax808846.RamComputes
open Budget
variable {w pc r i j k n b : ℕ} {p q : Program} {m m' : Mem}
  {x y : List ℕ} {f : ℕ → ℕ} {u : ℕ → List ℕ}

def total (f : ℕ → ℕ) (n : ℕ) := ((List.range n).map f).sum
def prints (u : ℕ → List ℕ) (n : ℕ) := (List.range n).flatMap u

theorem total_succ (f) (i) : total f (i+1) = total f i + f i := by
  simp [total,List.range_succ]

theorem prints_succ (u) (i) : prints u (i+1) = prints u i ++ u i := by
  simp [prints,List.range_succ]

theorem total_le (h : ∀ j < n, f j ≤ b) (hi : i ≤ n) : total f i ≤ n*b := by
  have aux (k) (hk : k ≤ n) : total f k ≤ k*b := by
    induction k with
    | zero => simp [total]
    | succ k ih =>
      rw [total_succ,Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) (h k hk)
  exact (aux i hi).trans (Nat.mul_le_mul_right _ hi)

/-- Register r holds the sum, r+1 the remaining iteration count, r+2 the
index, and r+3 the constant one. The loop body uses r+4 and higher. -/
def cycle (r pc : ℕ) (q : Program) : Program :=
  .jzero (r+1) (pc+1+q.length+4) :: (q ++ [
    .add r r (r+4),.sub (r+1) (r+1) (r+3),.add (r+2) (r+2) (r+3),.jump pc])

def loop (r pc : ℕ) (q : Program) : Program :=
  .set r 0 :: .set (r+2) 0 :: .set (r+3) 1 :: cycle r (pc+3) q

structure Frame (f : ℕ → ℕ) (n r : ℕ) (m₀ : Mem) (i : ℕ) (m : Mem) : Prop where
  preserve : Preserves r m₀ m
  sum : m r = total f i
  rem : m (r+1) = n-i
  index : m (r+2) = i
  one : m (r+3) = 1

theorem setup (code : Placed p pc (loop r pc q)) (hr : r+4 < 2^w) (hm : m (r+1) = n) :
    ∃ a, Travel w p x pc m y (pc+3) a y 3 ∧ Frame f n r m 0 a := by
  have t₁ := literal (x := x) (y := y) (m := m) code.head (show r < 2^w by omega) (by omega)
  have t₂ := literal (x := x) (y := y) (m := put m r 0) code.tail.head
    (show r+2 < 2^w by omega) (by omega)
  have t₃ := literal (x := x) (y := y) (m := put (put m r 0) (r+2) 0) code.tail.tail.head
    (show r+3 < 2^w by omega) (by omega)
  refine ⟨_,(t₁.thenDo t₂).thenDo t₃,⟨?_,?_,?_,?_,?_⟩⟩
  · intro j hj
    simp [put,show j ≠ r+3 by omega,show j ≠ r+2 by omega,show j ≠ r by omega]
  all_goals simp [put,hm,total]

theorem Frame.step {m₀ a a' : Mem} (h : Frame f n r m₀ i a) (code : Placed p pc (cycle r pc q))
    (hr : r+4 < 2^w) (hn : n < 2^w) (hi : i < n) (hb : total f (i+1) < 2^w)
    (keep : Preserves (r+4) a a') (eq : a' (r+4) = f i) :
    ∃ m', Travel w p x (pc+1+q.length) a' y pc m' y 4 ∧ Frame f n r m₀ (i+1) m' := by
  have body := code.tail.right
  have sum : Op.plus.fn (a' r) (a' (r+4)) = total f (i+1) := by
    rw [keep r (by omega),h.sum,eq,total_succ]; rfl
  have t₁ := arith_eq (x := x) (y := y) .plus body.head (show r < 2^w by omega)
    (by omega) hr sum hb
  let m₁ := put a' r (total f (i+1))
  have sub : Op.minus.fn (m₁ (r+1)) (m₁ (r+3)) = n-(i+1) := by
    simp [m₁,Op.fn,keep _ (show r+1 < r+4 by omega),keep _ (show r+3 < r+4 by omega),
      h.rem,h.one,Nat.sub_sub]
  have t₂ := arith_eq (x := x) (y := y) .minus body.tail.head (show r+1 < 2^w by omega)
    (by omega) (by omega) sub (by omega)
  let m₂ := put m₁ (r+1) (n-(i+1))
  have add : Op.plus.fn (m₂ (r+2)) (m₂ (r+3)) = i+1 := by
    simp [m₂,m₁,Op.fn,keep _ (show r+2 < r+4 by omega),keep _ (show r+3 < r+4 by omega),
      h.index,h.one]
  have t₃ := arith_eq (x := x) (y := y) .plus body.tail.tail.head (show r+2 < 2^w by omega)
    (by omega) (by omega) add (by omega)
  have done := ((t₁.thenDo t₂).thenDo t₃).thenDo (jump body.tail.tail.tail.head)
  refine ⟨_,done,⟨?_,?_,?_,?_,?_⟩⟩
  · intro j hj
    simp [m₂,m₁,put,show j ≠ r+2 by omega,show j ≠ r+1 by omega,show j ≠ r by omega,
      keep j (by omega),h.preserve j hj]
  all_goals simp [m₂,m₁,put,keep _ (show r+3 < r+4 by omega),h.one]


/-- The subprogram can be called at every iteration with only the registers
reserved by its enclosing loops and the current index fixed. -/
def BodyRuns (w : ℕ) (p : Program) (x : List ℕ) (pc r n : ℕ) (q : Program) (m : Mem)
    (f : ℕ → ℕ) (u : ℕ → List ℕ) (b : ℕ) :=
  ∀ i < n, ∀ a y, Preserves r m a → a (r+2) = i →
    ∃ a', Travel w p x (pc+1) a y (pc+1+q.length) a' (y ++ u i) b ∧
      a' (r+4) = f i ∧ Preserves (r+4) a a'

theorem cycles (code : Placed p pc (cycle r pc q)) (hr : r+4 < 2^w) (hn : n < 2^w)
    (bound : ∀ i < n, f i ≤ b) (hb : n*b < 2^w)
    (runBody : BodyRuns w p x pc r n q m f u b)
    {a} (init : Frame f n r m 0 a) (hi : i ≤ n) :
    ∃ a', Travel w p x pc a y pc a' (y ++ prints u i) (i*(b+5)) ∧ Frame f n r m i a' := by
  induction i with
  | zero => exact ⟨a,by simpa [prints] using (Travel.self (w := w) (p := p) (x := x)
      (pc := pc) (m := a) (y := y)),init⟩
  | succ i ih =>
    obtain ⟨a₁,t₁,h₁⟩ := ih (by omega)
    have ne : a₁ (r+1) ≠ 0 := by rw [h₁.rem]; omega
    have t₂ := t₁.thenDo (advance code.head (by omega) ne)
    obtain ⟨a₂,t₃,eq,keep⟩ := runBody i hi _ (y ++ prints u i) h₁.preserve h₁.index
    obtain ⟨a₃,t₄,h₃⟩ := h₁.step (x := x) (y := y ++ prints u i ++ u i) code hr hn hi
      ((total_le bound hi).trans_lt hb) keep eq
    refine ⟨a₃,?_,h₃⟩
    rw [prints_succ,← List.append_assoc,Nat.succ_mul]
    exact ((t₂.thenDo t₃).thenDo t₄).weaken (by omega)

theorem run_loop (code : Placed p pc (loop r pc q)) (hr : r+4 < 2^w) (hn : n < 2^w)
    (bound : ∀ i < n, f i ≤ b) (hb : n*b < 2^w) (hm : m (r+1) = n)
    (runBody : BodyRuns w p x (pc+3) r n q m f u b) :
    ∃ m', Travel w p x pc m y (pc + (loop r pc q).length) m' (y ++ prints u n) (n*(b+5)+4) ∧
      m' r = total f n ∧ Preserves r m m' := by
  obtain ⟨a,t₁,h₁⟩ := setup (x := x) (y := y) (f := f) code hr hm
  have atCycle : Placed p (pc+3) (cycle r (pc+3) q) := code.tail.tail.tail
  obtain ⟨a',t₂,h₂⟩ := cycles (y := y) atCycle hr hn bound hb runBody h₁ le_rfl
  have t₃ := (t₁.thenDo t₂).thenDo (branch atCycle.head (by omega) (by rw [h₂.rem,Nat.sub_self]))
  refine ⟨a',?_,h₂.sum,h₂.preserve⟩
  rw [show pc+(loop r pc q).length = pc+3+1+q.length+4 by
    simp [loop,cycle]; omega]
  exact t₃.weaken (by omega)


variable {α : Type} {X : Context α} {F : α → ℕ} {G : α → ℕ → ℕ}
  {U : α → ℕ → List ℕ}

abbrev Iter (F : α → ℕ) := (a : α) × Fin (F a)

def Context.loopVar (X : Context α) (F : α → ℕ) (r : ℕ) (hr : X.span ≤ r) :
    Context (Iter F) where
  input z := X.input z.1
  bit z := X.bit z.1
  span := r+3
  holds z m := X.holds z.1 m ∧ m (r+2) = z.2
  keep := by
    intro z a a' h k
    exact ⟨X.keep h.1 (k.shrink (by omega)),(k _ (by omega)).trans h.2⟩

theorem loopExtends (X : Context α) (F : α → ℕ) (r) (hr : X.span ≤ r) :
    Extends (X.loopVar F r hr) X Sigma.fst :=
  ⟨by simp [Context.loopVar]; omega,fun _ => rfl,fun _ _ h => h.1⟩

theorem loopIndex (hf : Calc X F) (hr : X.span ≤ r) :
    Calc (X.loopVar F r hr) (fun z => z.2.val) := by
  obtain ⟨B,q,hq⟩ := hf r hr
  apply Calc.reg (r+2) (by simp [Context.loopVar]) B
  · exact fun z => z.2.isLt.le.trans (hq.value z.1)
  · exact fun _ _ h => h.2

def loopCode (r : ℕ) (q l : Code) : Code := fun pc =>
  q pc ++ loop r (pc+(q pc).length) (l (pc+(q pc).length+4))

theorem Does.loop (hf : Calc X F)
    (body : ∀ r (hr : X.span ≤ r), Does (X.loopVar F r hr)
      (fun z => G z.1 z.2) (fun z => U z.1 z.2)) :
    Does X (fun a => total (G a) (F a)) (fun a => prints (U a) (F a)) := by
  intro r hr
  obtain ⟨B,q,hq⟩ := hf (r+1) (by omega)
  obtain ⟨C,l,hl⟩ := body r hr (r+4) (by simp [Context.loopVar])
  let D := B +ᵇ C +ᵇ B *ᵇ (C +ᵇ num 5) +ᵇ num (r+5)
  have bound (a : α) (i : ℕ) (hi : i < F a) : G a i ≤ C.val (X.size a) :=
    hl.value ⟨a,⟨i,hi⟩⟩
  have large (a : α) : F a * (C.val (X.size a)+5) ≤ B.val (X.size a) * (C.val (X.size a)+5) :=
    Nat.mul_le_mul_right _ (hq.value a)
  refine ⟨D,loopCode r q l,⟨?_,?_⟩⟩
  · intro a
    have := large a
    have le := Nat.mul_le_mul_left (F a) (Nat.le_add_right (C.val (X.size a)) 5)
    apply (total_le (bound a) le_rfl).trans
    simp only [D,plus,num,times]
    omega
  intro a w hw p pc atq m y hm
  simp only [D,plus,num,times] at hw ⊢
  have hv := hq.value a
  obtain ⟨m₁,t₁,eq,keep⟩ := hq.run a w (by omega) _ _ atq.left m y hm
  rw [List.append_nil] at t₁
  have := large a
  have le := Nat.mul_le_mul_left (F a) (Nat.le_add_right (C.val (X.size a)) 5)
  have br : BodyRuns w p (X.input a) (pc+(q pc).length+3) r (F a)
      (l (pc+(q pc).length+4)) m₁ (G a) (U a) (C.val (X.size a)) := by
    intro i hi m₂ y₂ fr idx
    have ha := keep.shrink (show X.span ≤ r+1 by omega)
    have hm₂ := X.keep hm (ha.trans (fr.shrink hr))
    have wc : C.val (X.size a) < 2^w := by omega
    exact hl.run ⟨a,⟨i,hi⟩⟩ w wc p _ atq.right.tail.tail.tail.tail.left m₂ y₂ ⟨hm₂,idx⟩
  obtain ⟨m₂,t₂,res,fr⟩ := run_loop (y := y) atq.right (by omega) (by omega)
    (bound a) (by omega) eq br
  refine ⟨m₂,?_,res,(keep.shrink (by omega)).trans fr⟩
  rw [loopCode,List.length_append,← Nat.add_assoc]
  exact (t₁.thenDo t₂).weaken (by omega)

end Lax334601Proofs.Machine
