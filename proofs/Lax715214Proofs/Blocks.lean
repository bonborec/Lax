import Lax715214Proofs.Terms
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic

namespace Lax715214Proofs.Machine
open Lax808846.Ram

abbrev Mem := ℕ → ℕ

/-- Block placement is invariant under extending the surrounding program. -/
def At (p : Program) (i : ℕ) (q : Program) : Prop :=
  ∃ l r, p = l ++ q ++ r ∧ l.length = i

def st (x : List ℕ) (i : ℕ) (m : Mem) : State := ⟨i,m,x,x,[]⟩

def Moves (w : ℕ) (p : Program) (x : List ℕ) (i : ℕ) (m : Mem)
    (j : ℕ) (m' : Mem) (c : ℕ) : Prop :=
  ∃ k ≤ c, run w p k (st x i m) = some (st x j m')

variable {w i j l a b c d r u v : ℕ} {p q z : Program} {m n o : Mem} {x : List ℕ}

theorem At.first (h : At p i (q ++ z)) : At p i q := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  exact ⟨l,z ++ r,by simp,rfl⟩

theorem At.second (h : At p i (q ++ z)) : At p (i + q.length) z := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  exact ⟨l ++ q,r,by simp, List.length_append⟩

theorem At.head {ins : Instr} (h : At p i (ins :: q)) : p[i]? = some ins := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  rw [List.append_assoc,List.getElem?_append_right le_rfl]
  simp

theorem At.tail {ins : Instr} (h : At p i (ins :: q)) : At p (i+1) q :=
  At.second (q := [ins]) h

theorem run_add (w : ℕ) (p : Program) (i j : ℕ) (s : State) :
    run w p (i+j) s = (run w p i s).bind (run w p j) := by
  induction i generalizing s with
  | zero => simp [run]
  | succ i ih =>
    rw [Nat.succ_add,run,run]
    cases step w p s <;> simp [ih]

theorem Moves.refl : Moves w p x i m i m 0 := ⟨0,le_rfl,rfl⟩

theorem Moves.trans (h : Moves w p x i m j n c) (k : Moves w p x j n l o d) :
    Moves w p x i m l o (c+d) := by
  obtain ⟨s,hs,eq⟩ := h
  obtain ⟨t,ht,eq'⟩ := k
  exact ⟨s+t,Nat.add_le_add hs ht,by rw [run_add,eq]; exact eq'⟩

theorem Moves.mono (h : Moves w p x i m j n c) (le : c ≤ d) :
    Moves w p x i m j n d := by
  obtain ⟨k,hk,hk'⟩ := h
  exact ⟨k,hk.trans le,hk'⟩

theorem tick {ins : Instr} (h : p[i]? = some ins)
    (e : ins.effect w (st x i m) = some (st x j n)) : Moves w p x i m j n 1 := by
  have eq : step w p (st x i m) = some (st x j n) := by
    change p[i]?.bind _ = _
    rw [h]
    exact e
  exact ⟨1,le_rfl,by rw [run,eq]; rfl⟩

def put (m : Mem) (a b : ℕ) : Mem := fun j => if j = a then b else m j

@[simp] theorem put_same (m : Mem) (a b : ℕ) : put m a b a = b := if_pos rfl

@[simp] theorem put_diff (m : Mem) (b : ℕ) (h : j ≠ a) : put m a b j = m j := if_neg h

theorem storeWord (m : Mem) (ha : a < 2^w) (hb : b < 2^w) :
    setCell w m a b = put m a b := by
  funext j
  simp [setCell,put,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]

theorem set (h : p[i]? = some (.set a b)) (ha : a < 2^w) (hb : b < 2^w) :
    Moves w p x i m (i+1) (put m a b) 1 :=
  tick h (by simp only [Instr.effect,st,storeWord m ha hb])

theorem load (h : p[i]? = some (.load a b)) (ha : a < 2^w) (hb : b < 2^w)
    (hm : m b < 2^w) (hv : m (m b) < 2^w) :
    Moves w p x i m (i+1) (put m a (m (m b))) 1 :=
  tick h (by simp [Instr.effect,st,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hm,storeWord m ha hv])

theorem store (h : p[i]? = some (.store a b)) (ha : a < 2^w) (hb : b < 2^w)
    (hm : m a < 2^w) (hv : m b < 2^w) :
    Moves w p x i m (i+1) (put m (m a) (m b)) 1 :=
  tick h (by simp [Instr.effect,st,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,storeWord m hm hv])

theorem readAt (h : p[i]? = some (.inputLoad a a)) (ha : a < 2^w) (hm : m a < 2^w)
    (eq : x[m a]?.getD 0 = v) (hv : v < 2^w) :
    Moves w p x i m (i+1) (put m a v) 1 :=
  tick h (by simp [Instr.effect,st,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hm,eq,storeWord m ha hv])

def Op.instr : Op → ℕ → ℕ → ℕ → Instr
  | .add => .add
  | .sub => .sub
  | .mul => .mul

theorem arith (op : Op) (h : p[i]? = some (op.instr r a b))
    (hr : r < 2^w) (ha : a < 2^w) (hb : b < 2^w)
    (eq : op.fn (m a) (m b) = v) (hv : v < 2^w) :
    Moves w p x i m (i+1) (put m r v) 1 := by
  apply tick h
  cases op <;> simp only [Op.instr,Op.fn] at * <;>
    simp only [Instr.effect,st,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,eq,storeWord m hr hv]

theorem jump (h : p[i]? = some (.jump j)) : Moves w p x i m j m 1 := tick h rfl

theorem jz (h : p[i]? = some (.jzero r j)) (hr : r < 2^w) (e : m r = 0) :
    Moves w p x i m j m 1 :=
  tick h (by simp [Instr.effect,st,Nat.mod_eq_of_lt hr,e])

theorem jnz (h : p[i]? = some (.jzero r j)) (hr : r < 2^w) (e : m r ≠ 0) :
    Moves w p x i m (i+1) m 1 :=
  tick h (by simp [Instr.effect,st,Nat.mod_eq_of_lt hr,e])

end Lax715214Proofs.Machine
