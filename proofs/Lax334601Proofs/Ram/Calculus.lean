import Lax334601Proofs.Ram.Machine

namespace Lax334601Proofs.Machine

set_option genSizeOfSpec false
set_option genInjectivity false

open Lax808846.Ram Lax808846.RamComputes

/-- A common bound for values, time, and register numbers. -/
structure Budget where
  val : ℕ → ℕ
  poly : ∃ c d : ℕ, ∀ n : ℕ, val n ≤ c * (n+1)^d

namespace Budget

def num (c : ℕ) : Budget := ⟨fun _ => c,c,0,by simp⟩
def len : Budget := ⟨id,1,1,by simp⟩

def plus (p q : Budget) : Budget where
  val n := p.val n + q.val n
  poly := by
    obtain ⟨a,b,h⟩ := p.poly
    obtain ⟨c,d,k⟩ := q.poly
    refine ⟨a+c,b+d,fun n => ?_⟩
    rw [Nat.add_mul]
    exact Nat.add_le_add
      ((h n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
      ((k n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))

def times (p q : Budget) : Budget where
  val n := p.val n * q.val n
  poly := by
    obtain ⟨a,b,h⟩ := p.poly
    obtain ⟨c,d,k⟩ := q.poly
    refine ⟨a*c,b+d,fun n => ?_⟩
    rw [Nat.pow_add]
    apply (Nat.mul_le_mul (h n) (k n)).trans
    exact le_of_eq (by ac_rfl)

scoped infixl:65 " +ᵇ " => Budget.plus
scoped infixl:70 " *ᵇ " => Budget.times

theorem majorant (p : Budget) :
    ∃ c d : ℕ, 0 < c ∧ ∀ n : ℕ, p.val n < c * (n+1)^d := by
  obtain ⟨c,d,h⟩ := p.poly
  refine ⟨c+1,d,by omega,fun n => (h n).trans_lt ?_⟩
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.lt_add_of_pos_right (Nat.pow_pos (by omega))

end Budget

open Budget

def word (x : List ℕ) (i : ℕ) := x[i]?.getD 0

/-- A context specifies the input and the read-only registers of an enclosing
loop. Other cells can have arbitrary values at the start of a computation. -/
structure Context (α : Type) where
  input : α → List ℕ
  bit : ∀ a i, word (input a) i ≤ 1
  span : ℕ
  holds : α → Mem → Prop
  keep : ∀ {a m m'}, holds a m → Preserves span m m' → holds a m'

def Context.root {α : Type} (x : α → List ℕ) (bit : ∀ a i, word (x a) i ≤ 1) : Context α :=
  ⟨x,bit,0,fun _ _ => True,fun _ _ => trivial⟩

def Context.size {α : Type} (X : Context α) (a : α) := (X.input a).length

/-- The block computes a number in register r and appends a list. A sum
of numbers and a concatenation of outputs share the same loop. -/
structure Implements {α : Type} (X : Context α) (f : α → ℕ) (u : α → List ℕ)
    (r : ℕ) (B : Budget) (q : Code) : Prop where
  value : ∀ a, f a ≤ B.val (X.size a)
  run : ∀ a w, B.val (X.size a) < 2^w →
    ∀ p pc, Placed p pc (q pc) → ∀ m y, X.holds a m →
    ∃ m', Travel w p (X.input a) pc m y (pc + (q pc).length) m' (y ++ u a)
      (B.val (X.size a)) ∧ m' r = f a ∧ Preserves r m m'

def Does {α : Type} (X : Context α) (f : α → ℕ) (u : α → List ℕ) :=
  ∀ r, X.span ≤ r → ∃ B q, Implements X f u r B q

def Calc {α : Type} (X : Context α) (f : α → ℕ) := Does X f (fun _ => [])
def Print {α : Type} (X : Context α) (u : α → List ℕ) := ∃ f, Does X f u

variable {α β γ : Type} {X : Context α} {Y : Context β} {Z : Context γ}
  {f g : α → ℕ} {u v : α → List ℕ} {r j : ℕ}

/-- An extension makes additional variables or facts available. -/
structure Extends (Y : Context β) (X : Context α) (π : β → α) : Prop where
  span : X.span ≤ Y.span
  input : ∀ b, Y.input b = X.input (π b)
  holds : ∀ b m, Y.holds b m → X.holds (π b) m

variable {π : β → α} {σ : γ → β}

theorem Extends.refl (X : Context α) : Extends X X id :=
  ⟨le_rfl,fun _ => rfl,fun _ _ h => h⟩

theorem Extends.trans (h : Extends Y X π) (k : Extends Z Y σ) : Extends Z X (π ∘ σ) :=
  ⟨h.span.trans k.span,fun c => (k.input c).trans (h.input _),
    fun c m hm => h.holds _ _ (k.holds c m hm)⟩

theorem Does.lift (h : Does X f u) (e : Extends Y X π) :
    Does Y (fun b => f (π b)) (fun b => u (π b)) := by
  intro r hr
  obtain ⟨B,q,hq⟩ := h r (e.span.trans hr)
  have he (b) : Y.size b = X.size (π b) := congrArg List.length (e.input b)
  refine ⟨B,q,⟨fun b => by rw [he]; exact hq.value _,?_⟩⟩
  intro b w hw p pc atq m y hm
  rw [he] at hw
  rw [he,e.input]
  exact hq.run _ _ hw _ _ atq m y (e.holds _ _ hm)

theorem Calc.lift (h : Calc X f) (e : Extends Y X π) :
    Calc Y (fun b => f (π b)) := Does.lift h e

theorem Calc.congr (h : Calc X f) (e : ∀ a, f a = g a) : Calc X g := funext e ▸ h

theorem Print.congr (h : Print X u) (e : ∀ a, u a = v a) : Print X v := funext e ▸ h


theorem finish {inp : α → List ℕ} {bit : ∀ a i, word (inp a) i ≤ 1}
    (h : Print (Context.root inp bit) u) :
    ∃ (p : Program) (c d : ℕ), 0 < c ∧ ∀ a w, c * ((inp a).length+1)^d ≤ 2^w →
      ∃ t ≤ c * ((inp a).length+1)^d, RunsTo w p ((inp a).length :: inp a) (u a) t := by
  obtain ⟨f,h⟩ := h
  obtain ⟨B,q,hq⟩ := h 0 le_rfl
  obtain ⟨c,d,hc,bd⟩ := B.majorant
  refine ⟨q 0,c,d,hc,?_⟩
  intro a w hw
  have placement : Placed (q 0) 0 (q 0) := ⟨[],[],by simp,rfl⟩
  obtain ⟨m,⟨k,le,run⟩,_⟩ := hq.run a w ((bd _).trans_le hw) _ _ placement (fun _ => 0) [] trivial
  let s := state (inp a) (0+(q 0).length) m ([] ++ u a)
  refine ⟨k,le.trans (bd _).le,k,s,run,?_,rfl,?_⟩
  · simp [step,s,state]
  · simp [terminalCost,s,state]

theorem Calc.const (X : Context α) (k : ℕ) : Calc X (fun _ => k) := by
  intro r _
  refine ⟨num (r+k+1),fun _ => [.set r k],⟨fun _ => by simp [num]; omega,?_⟩⟩
  intro a w hw p pc atq m y _
  simp only [num] at hw ⊢
  refine ⟨put m r k,?_,put_here _ _ _,preserves_put _ _ _⟩
  rw [List.append_nil]
  exact (literal atq.head (by omega) (by omega)).weaken (by omega)

theorem Calc.length (X : Context α) : Calc X X.size := by
  intro r _
  refine ⟨num (r+2) +ᵇ len,fun _ => [.set r 0,.inputLoad r r],⟨fun _ => by simp [plus,num,len],?_⟩⟩
  intro a w hw p pc atq m y _
  simp only [plus,num,len,id_eq] at hw ⊢
  let z := put m r 0
  refine ⟨put z r (X.size a),?_,put_here _ _ _,(preserves_put _ _ _).trans (preserves_put _ _ _)⟩
  rw [List.append_nil]
  apply Travel.weaken (i := 1+1) _ (by omega)
  apply (literal (x := X.input a) (m := m) (y := y) atq.head
    (show r < 2^w by omega) (by omega)).thenDo
  apply tick atq.tail.head
  simp [Instr.effect,state,Nat.mod_eq_of_lt (show r < 2^w by omega),
    storeWord (put m r 0) (show r < 2^w by omega)
      (show (X.input a).length < 2^w from show X.size a < _ by omega),z,Context.size]

theorem Calc.reg (idx : ℕ) (hi : idx < X.span) (B : Budget) (bound : ∀ a, f a ≤ B.val (X.size a))
    (ok : ∀ a m, X.holds a m → m idx = f a) : Calc X f := by
  intro r hr
  refine ⟨num (r+2) +ᵇ B,fun _ => [.set r 0,.add r idx r],
    ⟨fun a => (bound a).trans (Nat.le_add_left _ _),?_⟩⟩
  intro a w hw p pc atq m y hm
  simp only [plus,num] at hw ⊢
  have h1 := literal (x := X.input a) (y := y) (m := m) atq.head
    (show r < 2^w by omega) (by omega)
  have he : Op.plus.fn (put m r 0 idx) (put m r 0 r) = f a := by
    simp [Op.fn,put_away (show idx ≠ r by omega),ok a m hm]
  have hb := bound a
  have h2 := arith_eq (x := X.input a) (y := y) .plus atq.tail.head
    (show r < 2^w by omega) (show idx < 2^w by omega) (by omega) he (by omega)
  refine ⟨put (put m r 0) r (f a),?_,put_here _ _ _,(preserves_put _ _ _).trans (preserves_put _ _ _)⟩
  rw [List.append_nil]
  exact (h1.thenDo h2).weaken (by omega)

end Lax334601Proofs.Machine
