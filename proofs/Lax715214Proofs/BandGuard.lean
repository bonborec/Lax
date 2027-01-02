import Lax715214Proofs.BandBits

namespace Lax715214Proofs.Band

open Finset
open scoped Classical

abbrev Slot (N : ℕ) := Group N × Ix
abbrev Guard (N : ℕ) := Slot N × Bool
abbrev LocalGuard := Ix × Bool

variable {N : ℕ}

def seed (N : ℕ) (b : Bool) : Slot N := (seedGroup N b,0)
def Seed (x : Slot N) := SeedGroup x.1 ∧ x.2 = 0

theorem seed_iff {x : Slot N} : Seed x ↔ ∃ b, x = seed N b := by
  constructor
  · rintro ⟨⟨b,h⟩,e⟩
    exact ⟨b,Prod.ext h e⟩
  · rintro ⟨b,rfl⟩
    exact ⟨⟨b,rfl⟩,rfl⟩

@[simp] theorem seed_ok (b : Bool) : Seed (seed N b) := seed_iff.mpr ⟨b,rfl⟩

def proto (a b : Guard N) : Prop :=
  (successive a.1.1 b.1.1 ∧ dot a.1.2 b.1.2 + digit a.2 = digit b.2) ∨
    (solid a.1.1 b.1.1 ∧ dot a.1.2 b.1.2 = 0)

def partners (x y : Slot N) : Prop :=
  successive x.1 y.1 ∧ ¬(Seed x ∧ Seed y)

def guardEdge (a b : Guard N) : Prop :=
  (partners a.1 b.1 ∧ dot a.1.2 b.1.2 + digit a.2 = digit b.2) ∨
    (a.1 ≠ b.1 ∧ solid a.1.1 b.1.1 ∧ dot a.1.2 b.1.2 = 0)

theorem guard_symm {a b : Guard N} (h : guardEdge a b) : guardEdge b a := by
  rcases h with ⟨⟨s,e⟩,h⟩|⟨n,s,h⟩
  · exact .inl ⟨⟨successive_symm s,fun k => e k.symm⟩,by rw [dot_comm,bit_equ]; exact h⟩
  · exact .inr ⟨n.symm,solid_symm s,by rw [dot_comm]; exact h⟩

theorem guard_close {a b : Guard N} (h : guardEdge a b) : b.1.1 ∈ five a.1.1 :=
  mem_five.mpr (h.imp (fun h => h.1.1) (fun h => h.2.1))

theorem guard_proto {a b : Guard N} (diff : a.1 ≠ b.1) (ns : ¬Seed b.1) :
    guardEdge a b ↔ proto a b := by simp [guardEdge,partners,diff,ns,proto]

variable [NeZero N]
theorem guard_ne {a b : Guard N} (h : guardEdge a b) : a.1 ≠ b.1 :=
  h.elim (fun h e => successive_ne h.1.1 (congrArg Prod.fst e)) And.left

theorem guard_match {x y : Slot N} (h : partners x y) (a b : Bool) :
    guardEdge (x,a) (y,b) ↔ dot x.2 y.2 + digit a = digit b := by
  simp [guardEdge,h,fast_not_slow h.1]

theorem guard_split {x y : Slot N} (h : partners x y) (b : Bool) :
    ¬(guardEdge (x,false) (y,b) ↔ guardEdge (x,true) (y,b)) := by
  rw [guard_match h,guard_match h]
  exact bit_diff _ _ _ (fun e => Bool.false_ne_true (digit_inj (add_left_cancel e)))

omit [NeZero N] in
theorem guard_homogeneous {x y : Slot N} (h : ¬partners x y) (a b c d : Bool) :
    guardEdge (x,a) (y,b) ↔ guardEdge (x,c) (y,d) := by simp [guardEdge,h]

def around (x : Slot N) : Finset (Slot N) := fast x.1 ×ˢ univ
noncomputable def matched (x : Slot N) := (around x).filter (partners x)

omit [NeZero N] in
@[simp] theorem mem_around {x y : Slot N} : y ∈ around x ↔ successive x.1 y.1 :=
  by simp [around]

omit [NeZero N] in
@[simp] theorem mem_matched {x y : Slot N} : y ∈ matched x ↔ partners x y := by
  simp [matched,partners]

@[simp] theorem around_size (x : Slot N) : (around x).card = 8192 := by
  rw [around,card_product,fast_size,card_univ,indices]

theorem matched_normal {x : Slot N} (h : ¬Seed x) : matched x = around x := by
  ext y
  simp [partners,h]

theorem matched_seed {x : Slot N} (h : Seed x) : (matched x).card = 8191 := by
  obtain ⟨b,rfl⟩ := seed_iff.mp h
  have adj : successive (seedGroup N b) (seedGroup N (!b)) := by
    cases b
    · exact seeds_adj
    · exact successive_symm seeds_adj
  have e : matched (seed N b) = (around (seed N b)).erase (seed N (!b)) := by
    ext y
    rw [mem_matched,mem_erase,mem_around]
    constructor
    · rintro ⟨s,n⟩
      exact ⟨fun h => n ⟨seed_ok _,h ▸ seed_ok _⟩,s⟩
    · rintro ⟨ne,s⟩
      refine ⟨s,fun ⟨_,hs⟩ => ?_⟩
      obtain ⟨c,rfl⟩ := seed_iff.mp hs
      have neq : b ≠ c := fun h => successive_ne s (by rw [h])
      exact ne (by rw [show c = !b by cases b <;> cases c <;> simp_all])
  rw [e,card_erase_of_mem (mem_around.mpr adj),around_size]

end Lax715214Proofs.Band
