import Lax715214Proofs.BandSpec
import Lax715214Proofs.BandwidthGrid

namespace Lax715214Proofs.Band

open BandwidthGrid Finset
open scoped Classical

set_option genSizeOfSpec false in
set_option genInjectivity false in
structure Board where
  rows : ℕ
  cols : ℕ
  tall : 0 < rows
  wide : 0 < cols
  sign : ℕ → ℕ → Option Bool

set_option backward.isDefEq.respectTransparency false in
set_option genSizeOfSpec false in
inductive Role
  | copy | below | accum | previous
  deriving DecidableEq, Fintype
open Role

abbrev Pattern := Finset (Role × Bool)

def pattern (k : Fin 4) (down left last : Bool) (sign : Option Bool) : Pattern :=
  if k.val = 0 then
    if down then {(copy,false),(below,true)} else ∅
  else if k.val = 1 then
    if down then {(copy,true),(below,false)} else ∅
  else if k.val = 2 then
    insert (accum,false) ((if left then {(previous,true)} else ∅) ∪
      match sign with
      | none => ∅
      | some b => {(copy,b)})
  else if last then {(accum,true)} else ∅

theorem pattern_size (k : Fin 4) (d l t : Bool) (s : Option Bool) :
    (pattern k d l t s).card ≤ 3 := by
  unfold pattern
  split_ifs <;> first | exact card_le_two.trans (by decide) | simp
  all_goals cases s <;> simp

theorem pattern_distinct (k : Fin 4) (d l t : Bool) (s : Option Bool)
    (u : Role × Bool) (m : u ∈ pattern k d l t s)
    (v : Role × Bool) (n : v ∈ pattern k d l t s) (h : u.1 = v.1) : u = v := by
  unfold pattern at m n
  split_ifs at m n <;> simp at m n <;> grind

theorem pattern_below {k : Fin 4} {d l t : Bool} {s : Option Bool} {b : Bool}
    (m : (below,b) ∈ pattern k d l t s) : d = true := by
  unfold pattern at m
  split_ifs at m <;> cases s <;> simp_all

namespace Board
variable (B : Board)

def total := (B.rows+2)*B.cols
instance nonzero : NeZero B.total :=
  ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) B.wide)⟩

theorem total_eq : B.total = B.rows*B.cols + 2*B.cols := by rw [total,Nat.add_mul]
theorem cols_lt : B.cols < B.total := by have := B.wide; rw [total_eq]; omega

def box (a : Fin B.rows) (b : Fin B.cols) : Cell B.total :=
  ⟨(a.val+1)*B.cols + b.val,by
    have := Nat.mul_le_mul_right B.cols a.isLt
    rw [Nat.succ_mul] at this
    rw [total_eq,Nat.succ_mul]
    omega⟩

theorem box_bounds (a : Fin B.rows) (b : Fin B.cols) :
    B.cols ≤ (B.box a b).val ∧ (B.box a b).val + B.cols < B.total := by
  have := Nat.mul_le_mul_right B.cols a.isLt
  simp only [box,total_eq,Nat.succ_mul] at *
  omega

@[simp] theorem box_row (a : Fin B.rows) (b : Fin B.cols) :
    (B.box a b).val / B.cols = a.val + 1 := by
  simp only [box]
  rw [Nat.mul_comm,Nat.mul_add_div B.wide,Nat.div_eq_of_lt b.isLt,Nat.add_zero]

@[simp] theorem box_col (a : Fin B.rows) (b : Fin B.cols) :
    (B.box a b).val % B.cols = b.val := by
  simp only [box]
  rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt b.isLt]

theorem box_inj {a a' : Fin B.rows} {b b' : Fin B.cols}
    (e : B.box a b = B.box a' b') : a = a' ∧ b = b' := by
  have r := congrArg (fun c : Cell B.total => c.val / B.cols) e
  have s := congrArg (fun c : Cell B.total => c.val % B.cols) e
  simp at r s
  exact ⟨Fin.ext r,Fin.ext s⟩

def Active (c : Cell B.total) := 0 < c.val / B.cols ∧ c.val / B.cols ≤ B.rows

theorem box_active (a b) : B.Active (B.box a b) := by
  simp [Active]

theorem of_active (c : Cell B.total) (h : B.Active c) : ∃ a b, c = B.box a b := by
  unfold Active at h
  refine ⟨⟨c.val/B.cols-1,by omega⟩,⟨c.val%B.cols,Nat.mod_lt _ B.wide⟩,Fin.ext ?_⟩
  simp only [box,Nat.sub_add_cancel h.1]
  exact (Nat.div_add_mod' ..).symm

def rowPattern (a b : ℕ) (k : Fin 4) : Pattern :=
  pattern k (decide (a+1 < B.rows)) (decide (0 < b)) (decide (b+1 = B.cols)) (B.sign a b)

noncomputable def contents (c : Cell B.total) (k : Fin 4) :=
  if B.Active c then B.rowPattern (c.val/B.cols-1) (c.val%B.cols) k else ∅

@[simp] theorem contents_box (a b) (k : Fin 4) :
    B.contents (B.box a b) k = B.rowPattern a b k := by
  simp [contents,box_active]

def index (c : Cell B.total) : Role → ℕ
  | copy | accum => c.val
  | below => min (c.val + B.cols) (B.total - 1)
  | previous => c.val - 1

def prefixBit : Role → Bool
  | copy | below => false
  | accum | previous => true

def downBit : Role → Bool
  | below => true
  | _ => false

def name (c : Cell B.total) (r : Role) : Var B.total :=
  ((⟨B.index c r,by cases r <;> simp only [index] <;> omega⟩,false),prefixBit r)

def literal (c : Cell B.total) (l : Role × Bool) : Lit B.total :=
  (B.name c l.1,downBit l.1,l.2)

theorem name_inj (c : Cell B.total) (h : B.Active c) : Function.Injective (B.name c) := by
  obtain ⟨a,b,rfl⟩ := B.of_active c h
  have := B.box_bounds a b
  have := B.wide
  intro r s e
  cases r <;> cases s <;>
    simp [name,index,prefixBit,Fin.ext_iff] at e ⊢ <;> try omega

theorem near (a : Fin B.rows) (b : Fin B.cols) (r : Role) :
    (B.box a b).val = (B.name (B.box a b) r).1.1.val ∨
    (B.box a b).val = (B.name (B.box a b) r).1.1.val + 1 ∨
    (B.box a b).val + B.cols = (B.name (B.box a b) r).1.1.val := by
  have := B.box_bounds a b
  have := B.wide
  cases r <;> simp [name,index] <;> omega

theorem aligned (a : Fin B.rows) (b : Fin B.cols) (k : Fin 4)
    (l : Role × Bool) (m : l ∈ B.rowPattern a b k) :
    Nat.dist (place B.cols (B.box a b,downBit l.1))
      (place B.cols (B.name (B.box a b) l.1).1) ≤ 1 := by
  have h := B.box_bounds a b
  have p := B.wide
  rcases l with ⟨r,s⟩
  cases r with
  | below =>
    have down := of_decide_eq_true (pattern_below m)
    have h' := (B.box_bounds ⟨a.val+1,down⟩ b).2
    have e : (B.box ⟨a.val+1,down⟩ b).val = (B.box a b).val + B.cols := by
      simp only [box,Nat.succ_mul]; omega
    rw [e] at h'
    simp only [place,name,index,downBit,trackA,trackB,Nat.dist,if_true,Bool.false_eq_true,if_false]
    omega
  | _ =>
    simp only [place,name,index,downBit,trackA,Nat.dist,Bool.false_eq_true,if_false]
    omega

end Board
end Lax715214Proofs.Band
