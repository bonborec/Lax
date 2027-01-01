import Lax715214Proofs.Heap

namespace Lax715214Proofs.Machine
open Lax808846.Ram

/-- An execution that preserves the surrounding register file and heap. -/
structure Path (w b r : ℕ) (p : Program) (x : List ℕ) (i : ℕ) (m : Mem)
    (j : ℕ) (n : Mem) (c : ℕ) : Prop where
  move : Moves w p x i m j n c
  ok : Good w b n
  grow : Grows b r m n c

variable {b c d i j k l r a w u v : ℕ} {m n o : Mem} {p q : Program}
    {x : List ℕ} {s t : Tree}

theorem Path.trans (h : Path w b r p x i m j n c) (h' : Path w b r p x j n l o d) :
    Path w b r p x i m l o (c+d) :=
  ⟨h.move.trans h'.move,h'.ok,h.grow.trans h'.grow⟩

theorem Path.mono (h : Path w b r p x i m j n c) (hr : k ≤ r) (hc : c ≤ d) :
    Path w b k p x i m j n d :=
  ⟨h.move.mono hc,h.ok,h.grow.mono hr hc⟩

theorem fixed (g : Good w b m) (h : Moves w p x i m j m c) :
    Path w b r p x i m j m c :=
  ⟨h,g,(Grows.refl b r m).mono le_rfl (Nat.zero_le _)⟩

theorem assigned (g : Good w b m) (hr : 3 ≤ r) (rb : r < b) (hv : v < 2^w)
    (h : Moves w p x i m j (put m r v) 1) :
    Path w b r p x i m j (put m r v) 1 :=
  ⟨h,g.reg hr rb hv,Grows.reg hr rb _ _⟩

theorem copy (g : Good w b m) (hr : 3 ≤ r) (rb : r < b) (ab : a < b)
    (h : p[i]? = some (.add r a 2)) :
    Path w b r p x i m (i+1) (put m r (m a)) 1 := by
  apply assigned g hr rb (g.fits _)
  have := g.room
  exact arith .add h (by omega) (by omega) (by omega) (by simp [Op.fn,g.zero]) (g.fits _)

theorem deref (g : Good w b m) (hr : 3 ≤ r) (rb : r < b) (ab : a < b)
    (h : p[i]? = some (.load r a)) :
    Path w b r p x i m (i+1) (put m r (m (m a))) 1 :=
  assigned g hr rb (g.fits _) (load h (rb.trans g.room) (ab.trans g.room) (g.fits _) (g.fits _))

theorem second (g : Good w b m) (hr : 3 ≤ r) (rb : r < b)
    (h : At p i (.add r r 1 :: .load r r :: q))
    (ha : Holds b m (.pair s t) (m r)) :
    ∃ n, Path w b r p x i m (i+2) n 2 ∧ Holds b n t (n r) ∧ n (r+1) = m (r+1) := by
  have room := g.room
  obtain ⟨hb,hf,_,ht⟩ := ha
  have hv := hf.trans (g.fits 0)
  have step1 := assigned (x := x) g hr rb hv
    (arith .add h.head (by omega) (by omega) (by omega) (by simp [Op.fn,g.one]) hv)
  have step2 := deref (x := x) step1.ok hr rb rb h.tail.head
  refine ⟨_,step1.trans step2,?_,by simp⟩
  have hh := ht.grow (step1.grow.trans step2.grow)
  simp only [put_same,put_diff _ _ (show m r + 1 ≠ r by omega)] at hh ⊢
  exact hh

theorem emitPush (g : Good w b m) (hr : r ≤ b) (ab : a < b)
    (h : At p i (.store 0 a :: .add 0 0 1 :: q)) (fit : m 0 + 1 < 2^w) :
    Path w b r p x i m (i+2) (push m (m a)) 2 := by
  have := g.base
  have := g.free
  refine ⟨?_,g.push fit (g.fits a),Grows.push g hr _⟩
  refine (store (x := x) h.head (by omega) (by omega) (g.fits 0) (g.fits a)).trans (d := 1) ?_
  exact arith .add h.tail.head (by omega) (by omega) (by omega)
    (by simp [Op.fn,show 0 ≠ m 0 by omega,show 1 ≠ m 0 by omega,g.one]) fit

def finishPair (r : ℕ) : Program :=
  [.add r 0 2, .store 0 (r+1), .add 0 0 1, .store 0 (r+2), .add 0 0 1]

theorem makePair (g : Good w b m) (hr : 3 ≤ r) (rb : r+2 < b)
    (h : At p i (finishPair r)) (fit : m 0 + 2 < 2^w)
    (hs : Holds b m s (m (r+1))) (ht : Holds b m t (m (r+2))) :
    ∃ n, Path w b r p x i m (i+5) n 5 ∧ Holds b n (.pair s t) (n r) := by
  unfold finishPair at h
  have c := copy (x := x) g hr (by omega) (by omega) h.head
  have fit' : put m r (m 0) 0 + 2 < 2^w := by simpa [show 0 ≠ r by omega]
  have l := emitPush (x := x) c.ok (show r ≤ b by omega) (by omega) h.tail (by omega)
  have k := emitPush (x := x) l.ok (show r ≤ b by omega) (by omega) h.tail.tail.tail
    (by simp; omega)
  refine ⟨_,(c.trans l).trans k,?_⟩
  rw [push_reg (i := r) l.ok (by omega) (by omega),push_reg (i := r) c.ok (by omega) (by omega)]
  have he : put m r (m 0) r = put m r (m 0) 0 := by simp [show 0 ≠ r by omega]
  rw [he]
  apply pair_holds c.ok l.ok
  · rw [put_diff _ _ (show r+1 ≠ r by omega)]
    exact hs.grow c.grow
  · rw [push_reg c.ok (by omega) (by omega),put_diff _ _ (show r+2 ≠ r by omega)]
    exact ht.grow c.grow

end Lax715214Proofs.Machine
