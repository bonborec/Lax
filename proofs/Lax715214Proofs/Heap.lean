import Lax715214Proofs.Blocks

namespace Lax715214Proofs.Machine
open Lax808846.Ram

/-- Cell zero points to the first free word. The immutable cells 1 and 2
contain one and zero. Registers occupy the addresses below the heap base b. -/
structure Good (w b : ℕ) (m : Mem) : Prop where
  base : 3 ≤ b
  free : b ≤ m 0
  one : m 1 = 1
  zero : m 2 = 0
  fits : ∀ i, m i < 2 ^ w

/-- Previously allocated cells and registers below r are preserved. -/
structure Grows (b r : ℕ) (m n : Mem) (c : ℕ) : Prop where
  lo : m 0 ≤ n 0
  hi : n 0 ≤ m 0 + c
  heap : ∀ i, b ≤ i → i < m 0 → n i = m i
  regs : ∀ i, 0 < i → i < r → n i = m i

def Holds (b : ℕ) (m : Mem) : Tree → ℕ → Prop
  | .num x, i => i = x
  | .pair s t, i =>
      b ≤ i ∧ i + 1 < m 0 ∧ Holds b m s (m i) ∧ Holds b m t (m (i+1))

variable {b c d i j r w u v : ℕ} {m n o : Mem} {a s t : Tree}

theorem Good.room (g : Good w b m) : b < 2^w := lt_of_le_of_lt g.free (g.fits 0)

theorem Good.reg (g : Good w b m) (hr : 3 ≤ r) (_br : r < b) (hi : i < 2^w) :
    Good w b (put m r i) := by
  refine ⟨g.base, by simpa [show 0 ≠ r by omega] using g.free,
    by simp [show 1 ≠ r by omega,g.one],by simp [show 2 ≠ r by omega,g.zero],?_⟩
  intro j
  unfold put
  split
  · exact hi
  · exact g.fits j

theorem Grows.refl (b r : ℕ) (m : Mem) : Grows b r m m 0 :=
  ⟨le_rfl,le_rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

theorem Grows.reg (hr : 3 ≤ r) (br : r < b) (m : Mem) (v : ℕ) :
    Grows b r m (put m r v) 1 :=
  ⟨by simp [show 0 ≠ r by omega], by simp [show 0 ≠ r by omega],
   fun j hj _ => put_diff _ _ (by omega), fun j _ hj => put_diff _ _ (by omega)⟩

theorem Grows.mono (h : Grows b r m n c) (hj : j ≤ r) (hc : c ≤ d) : Grows b j m n d :=
  ⟨h.lo,h.hi.trans (Nat.add_le_add_left hc _),h.heap,fun _ hi ij => h.regs _ hi (ij.trans_le hj)⟩

theorem Grows.trans (h : Grows b r m n c) (k : Grows b r n o d) : Grows b r m o (c+d) :=
  ⟨h.lo.trans k.lo,by have := h.hi; have := k.hi; omega,
   fun i hi im => (k.heap _ hi (im.trans_le h.lo)).trans (h.heap _ hi im),
   fun i hi ir => (k.regs _ hi ir).trans (h.regs _ hi ir)⟩

theorem Holds.grow (h : Holds b m a i) (g : Grows b r m n c) : Holds b n a i := by
  induction a generalizing i with
  | num => exact h
  | pair a d ha hd =>
    obtain ⟨ib,im,h1,h2⟩ := h
    rw [Holds,g.heap _ ib (by omega),g.heap (i+1) (by omega) im]
    exact ⟨ib,im.trans_le g.lo,ha h1,hd h2⟩

theorem Holds.ne (h : Holds b m a i) (hb : 3 ≤ b) (e : a ≠ .num 0) : i ≠ 0 := by
  cases a with
  | num x => rw [Holds] at h; rw [h]; exact fun hx => e (hx ▸ rfl)
  | pair s t => have : b ≤ i := h.1; omega

/-- Append a word to the heap. -/
def push (m : Mem) (v : ℕ) : Mem := put (put m (m 0) v) 0 (m 0+1)

@[simp] theorem push_free (m : Mem) (v : ℕ) : push m v 0 = m 0+1 := put_same _ _ _

theorem push_reg (g : Good w b m) (hi : 0 < i) (ib : i < b) (v : ℕ) :
    push m v i = m i := by
  have := g.free
  simp [push,show i ≠ 0 by omega,show i ≠ m 0 by omega]

theorem push_here (g : Good w b m) (v : ℕ) : push m v (m 0) = v := by
  have := g.free
  have := g.base
  simp [push,show m 0 ≠ 0 by omega]

theorem Good.push (g : Good w b m) (h : m 0+1 < 2^w) (hv : v < 2^w) :
    Good w b (Machine.push m v) := by
  have := g.base
  refine ⟨g.base,by simp; have := g.free; omega,
    (push_reg g (by decide : 0 < 1) (by omega) v).trans g.one,
    (push_reg g (by decide : 0 < 2) (by omega) v).trans g.zero,?_⟩
  intro i
  simp only [Machine.push,put]
  split
  · exact h
  split
  · exact hv
  · exact g.fits _

theorem Grows.push (g : Good w b m) (hr : r ≤ b) (v : ℕ) :
    Grows b r m (Machine.push m v) 2 := by
  have := g.base
  exact ⟨by simp,by simp,fun i ib im => by
    simp [Machine.push,show i ≠ 0 by omega,show i ≠ m 0 by omega],
    fun _ hi ir => push_reg g hi (ir.trans_le hr) v⟩

theorem pair_holds (g : Good w b m) (g' : Good w b (push m u))
    (hu : Holds b m s u) (hv : Holds b m t v) :
    Holds b (push (push m u) v) (.pair s t) (m 0) := by
  have gr := Grows.push g' le_rfl v
  have both := (Grows.push g le_rfl u).trans gr
  have h : m 0 + 1 = push m u 0 := rfl
  rw [Holds,gr.heap _ g.free (by simp),push_here g,h,push_here g']
  exact ⟨g.free,by simp,hu.grow both,hv.grow both⟩

end Lax715214Proofs.Machine
