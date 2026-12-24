import Lax808846.RamComputes

namespace Lax334601Proofs.Machine

set_option genSizeOfSpec false

open Lax808846.Ram Lax808846.RamComputes

abbrev Mem := ℕ → ℕ
abbrev Code := ℕ → Program

/-- A proof of placement lets a block be verified before it is linked. -/
def Placed (p : Program) (pc : ℕ) (q : Program) :=
  ∃ l r, p = l ++ q ++ r ∧ l.length = pc

def state (x : List ℕ) (pc : ℕ) (m : Mem) (y : List ℕ) : State :=
  ⟨pc,m,x.length :: x,x.length :: x,y⟩

/-- The input tape is immutable and we never consume it. -/
def Travel (w : ℕ) (p : Program) (x : List ℕ)
    (pc : ℕ) (m : Mem) (y : List ℕ) (pc' : ℕ) (m' : Mem) (y' : List ℕ) (bound : ℕ) :=
  ∃ k ≤ bound, run w p k (state x pc m y) = some (state x pc' m' y')

variable {w pc pc' pc'' r i j k d : ℕ} {p q l : Program} {m m' m'' : Mem}
  {x y y' y'' : List ℕ}

theorem Placed.left (h : Placed p pc (q ++ l)) : Placed p pc q := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  exact ⟨a,l ++ b,by simp,rfl⟩

theorem Placed.right (h : Placed p pc (q ++ l)) : Placed p (pc+q.length) l := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  exact ⟨a ++ q,b,by simp,List.length_append⟩

theorem Placed.head {v : Instr} (h : Placed p pc (v :: q)) : p[pc]? = some v := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  rw [List.append_assoc,List.getElem?_append_right (le_refl _)]
  simp

theorem Placed.tail {v : Instr} (h : Placed p pc (v :: q)) : Placed p (pc+1) q :=
  Placed.right (q := [v]) h

theorem run_add (w : ℕ) (p : Program) (i j : ℕ) (s : State) :
    run w p (i+j) s = (run w p i s).bind (run w p j) := by
  induction i generalizing s with
  | zero => simp [run]
  | succ i ih =>
    rw [Nat.succ_add,run,run]
    cases step w p s <;> simp [ih]

theorem Travel.thenDo (h : Travel w p x pc m y pc' m' y' i)
    (h' : Travel w p x pc' m' y' pc'' m'' y'' j) :
    Travel w p x pc m y pc'' m'' y'' (i+j) := by
  obtain ⟨a,la,ha⟩ := h
  obtain ⟨b,lb,hb⟩ := h'
  exact ⟨a+b,Nat.add_le_add la lb,by rw [run_add,ha]; exact hb⟩

theorem Travel.weaken (h : Travel w p x pc m y pc' m' y' i) (le : i ≤ j) :
    Travel w p x pc m y pc' m' y' j := by
  obtain ⟨a,la,ha⟩ := h
  exact ⟨a,la.trans le,ha⟩

theorem Travel.self : Travel w p x pc m y pc m y 0 := ⟨0,le_rfl,rfl⟩

theorem tick {v : Instr} (fetch : p[pc]? = some v)
    (effect : v.effect w (state x pc m y) = some (state x pc' m' y')) :
    Travel w p x pc m y pc' m' y' 1 := by
  refine ⟨1,le_rfl,?_⟩
  have hs : step w p (state x pc m y) = some (state x pc' m' y') := by
    unfold step
    change p[pc]?.bind _ = _
    rw [fetch]
    exact effect
  rw [run,hs]
  rfl

def put (m : Mem) (i v : ℕ) : Mem := fun j => if j = i then v else m j

@[simp] theorem put_here (m : Mem) (i v : ℕ) : put m i v i = v := if_pos rfl
@[simp] theorem put_away {j i : ℕ} (h : j ≠ i) (m : Mem) (v) : put m i v j = m j := if_neg h

theorem storeWord (m : Mem) (hi : i < 2^w) (hj : j < 2^w) :
    setCell w m i j = put m i j := by
  funext a
  simp only [setCell,put,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]

def Preserves (r : ℕ) (m m' : Mem) := ∀ j, j < r → m' j = m j

theorem Preserves.shrink (h : Preserves r m m') (le : i ≤ r) : Preserves i m m' :=
  fun j hj => h j (hj.trans_le le)

theorem Preserves.trans (h : Preserves r m m') (h' : Preserves r m' m'') : Preserves r m m'' :=
  fun j hj => (h' j hj).trans (h j hj)

theorem preserves_put (m : Mem) (i v : ℕ) : Preserves i m (put m i v) :=
  fun _ hj => put_away (ne_of_lt hj) _ _

theorem literal (fetch : p[pc]? = some (.set r i)) (hr : r < 2^w) (hi : i < 2^w) :
    Travel w p x pc m y (pc+1) (put m r i) y 1 :=
  tick fetch (by simp only [Instr.effect,state,storeWord m hr hi])

theorem branch (fetch : p[pc]? = some (.jzero r k)) (hr : r < 2^w) (he : m r = 0) :
    Travel w p x pc m y k m y 1 :=
  tick fetch (by simp [Instr.effect,state,Nat.mod_eq_of_lt hr,he])

theorem advance (fetch : p[pc]? = some (.jzero r k)) (hr : r < 2^w) (he : m r ≠ 0) :
    Travel w p x pc m y (pc+1) m y 1 :=
  tick fetch (by simp [Instr.effect,state,Nat.mod_eq_of_lt hr,he])

theorem jump (fetch : p[pc]? = some (.jump k)) :
    Travel w p x pc m y k m y 1 := tick fetch rfl

inductive Op
  | plus | minus | times | quot

def Op.fn : Op → ℕ → ℕ → ℕ
  | .plus => (· + ·)
  | .minus => (· - ·)
  | .times => (· * ·)
  | .quot => (· / ·)

def Op.instr : Op → ℕ → ℕ → ℕ → Instr
  | .plus => .add
  | .minus => .sub
  | .times => .mul
  | .quot => .div

theorem arith (op : Op) (fetch : p[pc]? = some (op.instr r i j))
    (hr : r < 2^w) (hi : i < 2^w) (hj : j < 2^w) (hb : op.fn (m i) (m j) < 2^w) :
    Travel w p x pc m y (pc+1) (put m r (op.fn (m i) (m j))) y 1 := by
  apply tick fetch
  have hc := storeWord m hr hb
  cases op <;> simp only [Op.instr,Op.fn] at * <;>
    simp only [Instr.effect,state,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,hc]

theorem arith_eq (op : Op) (fetch : p[pc]? = some (op.instr r i j))
    (hr : r < 2^w) (hi : i < 2^w) (hj : j < 2^w)
    (eq : op.fn (m i) (m j) = k) (hb : k < 2^w) :
    Travel w p x pc m y (pc+1) (put m r k) y 1 := by
  subst k
  exact arith op fetch hr hi hj hb

end Lax334601Proofs.Machine
