import Lax334601Proofs.CW7.Tasks

/-!
The board of a shape with numbered leaves. A fork is named by the leaf interval `[lo, hi)` of
its subtree and the start `mid` of its right child; a leaf by its number. Adjacency of body and
wall vertices is then an interval test.
-/

namespace Lax334601Proofs.CW7.Flat

set_option autoImplicit false

/-- The local body vertices of a fork. -/
inductive FKind where
  | x (i : Bool)
  | d (i : Bool)
  | z
  | e

namespace FKind

def hue : FKind → Bool
  | .x _ | .d _ => false
  | .z | .e => true

def aux : FKind → Bool
  | .d _ | .e => true
  | _ => false

def edge : FKind → FKind → Prop
  | .x i, .x j => i ≠ j
  | .x i, .d j | .d j, .x i => i = j
  | .z, .e | .e, .z => True
  | _, _ => False

/-- Seeing a wall on the left (`false`) or right (`true`) side. -/
def sees : FKind → Bool → Prop
  | .x i, s => i ≠ s
  | .z, s => s = false
  | .d _, _ | .e, _ => True

end FKind

/-- A flat body vertex: a node with the leaf interval `[par.1, par.2)` of its parent, which is
`(0, 0)` at the root. -/
inductive FB where
  | fnode (par : ℕ × ℕ) (lo mid hi : ℕ) (k : FKind)
  | lnode (par : ℕ × ℕ) (q : ℕ) (k : Leaf.Node)

/-- A flat wall vertex: a leaf and one of its two walls. -/
structure FW where
  q : ℕ
  bit : Bool

/-- Membership of a leaf in the interval of an optional parent. -/
def inPar (p : ℕ × ℕ) (q : ℕ) : Prop := p.1 ≤ q ∧ q < p.2

namespace FB

def hue : FB → Bool
  | .fnode _ _ _ _ k => k.hue
  | .lnode _ _ k => Leaf.hue k

/-- The auxiliary vertices of the whole board: the local ones at the root. -/
def laux : FB → Bool
  | .fnode _ _ _ _ k => k.aux
  | .lnode _ _ k => Leaf.aux k

def par : FB → ℕ × ℕ
  | .fnode p _ _ _ _ => p
  | .lnode p _ _ => p

def aux (x : FB) : Bool := x.par.2 == 0 && x.laux

def lo : FB → ℕ
  | .fnode _ a _ _ _ => a
  | .lnode _ q _ => q

def hi : FB → ℕ
  | .fnode _ _ _ c _ => c
  | .lnode _ q _ => q + 1

def edge : FB → FB → Prop
  | .fnode p a b c k, .fnode p' a' b' c' k' => p = p' ∧ a = a' ∧ b = b' ∧ c = c' ∧ k.edge k'
  | .lnode p q k, .lnode p' q' k' => p = p' ∧ q = q' ∧ Leaf.edge k k'
  | _, _ => False

/-- A wall inside the subtree is seen as at the node; a wall in the sibling subtree unless the
vertex is auxiliary there; every other wall. -/
def sees (x : FB) (w : FW) : Prop :=
  if x.lo ≤ w.q ∧ w.q < x.hi then
    (match x with
      | .fnode _ _ b _ k => k.sees (decide (b ≤ w.q))
      | .lnode _ _ k => Leaf.sees k w.bit)
  else inPar x.par w.q → x.laux = false

theorem edge_lo {x y : FB} (h : x.edge y) : x.lo = y.lo ∧ x.hi = y.hi := by
  cases x <;> cases y <;> simp_all [edge, lo, hi]

end FB

open Shape

/-- The flat name of a body vertex, with leaves numbered from `o`. -/
def flatB : (t : Shape) → ℕ × ℕ → ℕ → t.board.B → FB
  | .leaf, p, o, k => .lnode p o k
  | .fork l r, _, o, .old false x => flatB l ((o, o + l.cap + r.cap)) o x
  | .fork l r, _, o, .old true x => flatB r ((o, o + l.cap + r.cap)) (o + l.cap) x
  | .fork l r, p, o, .x i => .fnode p o (o + l.cap) (o + l.cap + r.cap) (.x i)
  | .fork l r, p, o, .d i => .fnode p o (o + l.cap) (o + l.cap + r.cap) (.d i)
  | .fork l r, p, o, .z => .fnode p o (o + l.cap) (o + l.cap + r.cap) .z
  | .fork l r, p, o, .e => .fnode p o (o + l.cap) (o + l.cap + r.cap) .e

/-- The flat name of a wall vertex. -/
def flatW : (t : Shape) → ℕ → t.board.W → FW
  | .leaf, o, b => ⟨o, b⟩
  | .fork l _, o, ⟨false, w⟩ => flatW l o w
  | .fork l _, o, ⟨true, w⟩ => flatW _ (o + l.cap) w

section
variable (l r : Shape) (p : ℕ × ℕ) (o : ℕ)

theorem sees_ff (x : l.board.B) (w : l.board.W) :
    (Shape.fork l r).board.sees (Branch.Body.old false x) ⟨false, w⟩ ↔ l.board.sees x w :=
  Branch.sees_self (a := pair l.board r.board) false x w
theorem sees_tt (x : r.board.B) (w : r.board.W) :
    (Shape.fork l r).board.sees (Branch.Body.old true x) ⟨true, w⟩ ↔ r.board.sees x w :=
  Branch.sees_self (a := pair l.board r.board) true x w
theorem sees_ft (x : l.board.B) (w : r.board.W) :
    (Shape.fork l r).board.sees (Branch.Body.old false x) ⟨true, w⟩ ↔ l.board.aux x = false :=
  Branch.sees_other (a := pair l.board r.board) false x w
theorem sees_tf (x : r.board.B) (w : l.board.W) :
    (Shape.fork l r).board.sees (Branch.Body.old true x) ⟨false, w⟩ ↔ r.board.aux x = false :=
  Branch.sees_other (a := pair l.board r.board) true x w

end

theorem flatB_hue : ∀ (t : Shape) (p : ℕ × ℕ) (o : ℕ) (x : t.board.B),
    (flatB t p o x).hue = t.board.hue x
  | .leaf, _, _, _ => rfl
  | .fork l _, _, o, .old false x => flatB_hue l _ o x
  | .fork _ r, _, _, .old true x => flatB_hue r _ _ x
  | .fork _ _, _, _, .x _ => rfl
  | .fork _ _, _, _, .d _ => rfl
  | .fork _ _, _, _, .z => rfl
  | .fork _ _, _, _, .e => rfl

theorem flatB_par : ∀ (t : Shape) (p : ℕ × ℕ) (o : ℕ) (x : t.board.B),
    (flatB t p o x).par = p ∨ 0 < (flatB t p o x).par.2
  | .leaf, _, _, _ => .inl rfl
  | .fork l r, _, o, .old false x => .inr <| by
      show 0 < (flatB l (o, o + l.cap + r.cap) o x).par.2
      rcases flatB_par l (o, o + l.cap + r.cap) o x with h | h
      · rw [h]; have := l.positive; show 0 < o + l.cap + r.cap; omega
      · exact h
  | .fork l r, _, o, .old true x => .inr <| by
      show 0 < (flatB r (o, o + l.cap + r.cap) (o + l.cap) x).par.2
      rcases flatB_par r (o, o + l.cap + r.cap) (o + l.cap) x with h | h
      · rw [h]; have := l.positive; show 0 < o + l.cap + r.cap; omega
      · exact h
  | .fork _ _, _, _, .x _ => .inl rfl
  | .fork _ _, _, _, .d _ => .inl rfl
  | .fork _ _, _, _, .z => .inl rfl
  | .fork _ _, _, _, .e => .inl rfl

theorem flatB_aux_some (t : Shape) (p : ℕ × ℕ) (o : ℕ) (x : t.board.B) (hp : 0 < p.2) :
    (flatB t p o x).aux = false := by
  have : (flatB t p o x).par.2 ≠ 0 := by
    rcases flatB_par t p o x with h | h <;> [rw [h]; skip] <;> omega
  simp [FB.aux, this]

theorem flatB_aux : ∀ (t : Shape) (o : ℕ) (x : t.board.B), (flatB t (0, 0) o x).aux = t.board.aux x
  | .leaf, _, _ => rfl
  | .fork l r, o, .old false x =>
      flatB_aux_some l _ o x (by have := l.positive; show 0 < o + l.cap + r.cap; omega)
  | .fork l r, o, .old true x =>
      flatB_aux_some r _ _ x (by have := l.positive; show 0 < o + l.cap + r.cap; omega)
  | .fork _ _, _, .x _ => rfl
  | .fork _ _, _, .d _ => rfl
  | .fork _ _, _, .z => rfl
  | .fork _ _, _, .e => rfl

theorem flatW_range : ∀ (t : Shape) (o : ℕ) (w : t.board.W),
    o ≤ (flatW t o w).q ∧ (flatW t o w).q < o + t.cap
  | .leaf, o, _ => ⟨le_rfl, by show o < o + 1; omega⟩
  | .fork l r, o, ⟨false, w⟩ => by
      have := flatW_range l o w
      show o ≤ (flatW l o w).q ∧ (flatW l o w).q < o + (l.cap + r.cap)
      omega
  | .fork l r, o, ⟨true, w⟩ => by
      have := flatW_range r (o + l.cap) w
      show o ≤ (flatW r (o + l.cap) w).q ∧ (flatW r (o + l.cap) w).q < o + (l.cap + r.cap)
      omega

theorem flatB_range : ∀ (t : Shape) (p : ℕ × ℕ) (o : ℕ) (x : t.board.B),
    o ≤ (flatB t p o x).lo ∧ (flatB t p o x).lo < (flatB t p o x).hi ∧
      (flatB t p o x).hi ≤ o + t.cap
  | .leaf, _, o, _ => by show o ≤ o ∧ o < o + 1 ∧ o + 1 ≤ o + 1; omega
  | .fork l r, _, o, .old false x => by
      have := flatB_range l ((o, o + l.cap + r.cap)) o x
      show o ≤ (flatB l _ o x).lo ∧ (flatB l _ o x).lo < (flatB l _ o x).hi ∧
        (flatB l _ o x).hi ≤ o + (l.cap + r.cap)
      omega
  | .fork l r, _, o, .old true x => by
      have := flatB_range r ((o, o + l.cap + r.cap)) (o + l.cap) x
      show o ≤ (flatB r _ _ x).lo ∧ (flatB r _ _ x).lo < (flatB r _ _ x).hi ∧
        (flatB r _ _ x).hi ≤ o + (l.cap + r.cap)
      omega
  | .fork l r, _, o, .x _ => by
      have := l.positive; have := r.positive
      show o ≤ o ∧ o < o + l.cap + r.cap ∧ o + l.cap + r.cap ≤ o + (l.cap + r.cap); omega
  | .fork l r, _, o, .d _ => by
      have := l.positive; have := r.positive
      show o ≤ o ∧ o < o + l.cap + r.cap ∧ o + l.cap + r.cap ≤ o + (l.cap + r.cap); omega
  | .fork l r, _, o, .z => by
      have := l.positive; have := r.positive
      show o ≤ o ∧ o < o + l.cap + r.cap ∧ o + l.cap + r.cap ≤ o + (l.cap + r.cap); omega
  | .fork l r, _, o, .e => by
      have := l.positive; have := r.positive
      show o ≤ o ∧ o < o + l.cap + r.cap ∧ o + l.cap + r.cap ≤ o + (l.cap + r.cap); omega

theorem sees_local_fork {p : ℕ × ℕ} {a b c : ℕ} {k : FKind} {w : FW}
    (h : a ≤ w.q ∧ w.q < c) : (FB.fnode p a b c k).sees w ↔ k.sees (decide (b ≤ w.q)) := by
  unfold FB.sees
  split_ifs with h'
  · rfl
  · exact absurd h h'

theorem sees_outside {x : FB} {w : FW} (h : ¬ (x.lo ≤ w.q ∧ w.q < x.hi)) :
    x.sees w ↔ (inPar x.par w.q → x.laux = false) := by
  simp only [FB.sees, if_neg h]

/-- A wall outside the subtree. -/
theorem flatB_far : ∀ (t : Shape) (p : ℕ × ℕ) (o : ℕ) (x : t.board.B) (w : FW),
    ¬ (o ≤ w.q ∧ w.q < o + t.cap) →
    ((flatB t p o x).sees w ↔ (inPar p w.q → t.board.aux x = false))
  | .leaf, p, o, k, w, h => by
      rw [sees_outside (by show ¬ (o ≤ w.q ∧ w.q < o + 1); simpa [cap] using h)]
      rfl
  | .fork l r, p, o, .old false x, w, h => by
      have ih := flatB_far l ((o, o + l.cap + r.cap)) o x w (by simp only [cap] at h; omega)
      have hn : ¬ inPar ((o, o + l.cap + r.cap)) w.q := by
        simp only [inPar, cap] at h ⊢; omega
      show (flatB l _ o x).sees w ↔ (inPar p w.q → false = false)
      rw [ih]; simp [hn]
  | .fork l r, p, o, .old true x, w, h => by
      have ih := flatB_far r ((o, o + l.cap + r.cap)) (o + l.cap) x w
        (by simp only [cap] at h; omega)
      have hn : ¬ inPar ((o, o + l.cap + r.cap)) w.q := by
        simp only [inPar, cap] at h ⊢; omega
      show (flatB r _ _ x).sees w ↔ (inPar p w.q → false = false)
      rw [ih]; simp [hn]
  | .fork l r, p, o, .x i, w, h => by
      rw [show flatB (.fork l r) p o (.x i) = .fnode p o (o + l.cap) (o + l.cap + r.cap) (.x i)
        from rfl, sees_outside (by simp only [cap] at h; simp only [FB.lo, FB.hi]; omega)]; rfl
  | .fork l r, p, o, .d i, w, h => by
      rw [show flatB (.fork l r) p o (.d i) = .fnode p o (o + l.cap) (o + l.cap + r.cap) (.d i)
        from rfl, sees_outside (by simp only [cap] at h; simp only [FB.lo, FB.hi]; omega)]; rfl
  | .fork l r, p, o, .z, w, h => by
      rw [show flatB (.fork l r) p o .z = .fnode p o (o + l.cap) (o + l.cap + r.cap) .z
        from rfl, sees_outside (by simp only [cap] at h; simp only [FB.lo, FB.hi]; omega)]; rfl
  | .fork l r, p, o, .e, w, h => by
      rw [show flatB (.fork l r) p o .e = .fnode p o (o + l.cap) (o + l.cap + r.cap) .e
        from rfl, sees_outside (by simp only [cap] at h; simp only [FB.lo, FB.hi]; omega)]; rfl

theorem side_false {l : Shape} {o : ℕ} (w : l.board.W) :
    decide (o + l.cap ≤ (flatW l o w).q) = false := by
  have := flatW_range l o w; simp; omega

theorem side_true {l r : Shape} {o : ℕ} (w : r.board.W) :
    decide (o + l.cap ≤ (flatW r (o + l.cap) w).q) = true := by
  have := flatW_range r (o + l.cap) w; simp; omega

theorem flatB_sees : ∀ (t : Shape) (p : ℕ × ℕ) (o : ℕ) (x : t.board.B) (w : t.board.W),
    t.board.sees x w ↔ (flatB t p o x).sees (flatW t o w)
  | .leaf, p, o, k, b => by
      show Leaf.sees k b ↔ (FB.lnode p o k).sees ⟨o, b⟩
      simp [FB.sees, FB.lo, FB.hi]
  | .fork l r, p, o, .old false x, ⟨false, w⟩ =>
      (sees_ff l r x w).trans (flatB_sees l _ o x w)
  | .fork l r, p, o, .old true x, ⟨true, w⟩ =>
      (sees_tt l r x w).trans (flatB_sees r _ _ x w)
  | .fork l r, p, o, .old false x, ⟨true, w⟩ => by
      have hr := flatW_range r (o + l.cap) w
      refine (sees_ft l r x w).trans ?_
      show _ ↔ (flatB l _ o x).sees (flatW r (o + l.cap) w)
      rw [flatB_far l _ o x _ (by omega)]
      simp only [inPar]
      constructor
      · exact fun h _ => h
      · exact fun h => h (by omega)
  | .fork l r, p, o, .old true x, ⟨false, w⟩ => by
      have hl := flatW_range l o w
      refine (sees_tf l r x w).trans ?_
      show _ ↔ (flatB r _ _ x).sees (flatW l o w)
      rw [flatB_far r _ _ x _ (by omega)]
      simp only [inPar]
      constructor
      · exact fun h _ => h
      · exact fun h => h (by have := r.positive; omega)
  | .fork l r, p, o, .x i, ⟨false, w⟩ => by
      have h := flatW_range l o w
      show i ≠ false ↔ _
      rw [show flatW (.fork l r) o ⟨false, w⟩ = flatW l o w from rfl,
        show flatB (.fork l r) p o (.x i) = .fnode p o (o + l.cap) (o + l.cap + r.cap) (.x i) from rfl,
        sees_local_fork (by have := r.positive; omega), side_false (l := l) (o := o) w]
      rfl
  | .fork l r, p, o, .x i, ⟨true, w⟩ => by
      have h := flatW_range r (o + l.cap) w
      show i ≠ true ↔ _
      rw [show flatW (.fork l r) o ⟨true, w⟩ = flatW r (o + l.cap) w from rfl,
        show flatB (.fork l r) p o (.x i) = .fnode p o (o + l.cap) (o + l.cap + r.cap) (.x i) from rfl,
        sees_local_fork (by omega), side_true (l := l) (r := r) (o := o) w]
      rfl
  | .fork l r, p, o, .z, ⟨false, w⟩ => by
      have h := flatW_range l o w
      show false = false ↔ _
      rw [show flatW (.fork l r) o ⟨false, w⟩ = flatW l o w from rfl,
        show flatB (.fork l r) p o .z = .fnode p o (o + l.cap) (o + l.cap + r.cap) .z from rfl,
        sees_local_fork (by have := r.positive; omega), side_false (l := l) (o := o) w]
      rfl
  | .fork l r, p, o, .z, ⟨true, w⟩ => by
      have h := flatW_range r (o + l.cap) w
      show true = false ↔ _
      rw [show flatW (.fork l r) o ⟨true, w⟩ = flatW r (o + l.cap) w from rfl,
        show flatB (.fork l r) p o .z = .fnode p o (o + l.cap) (o + l.cap + r.cap) .z from rfl,
        sees_local_fork (by omega), side_true (l := l) (r := r) (o := o) w]
      rfl
  | .fork l r, p, o, .d i, w => by
      have h := flatW_range (.fork l r) o w
      simp only [cap] at h
      show True ↔ _
      rw [show flatB (.fork l r) p o (.d i) = .fnode p o (o + l.cap) (o + l.cap + r.cap) (.d i)
        from rfl, sees_local_fork (by omega)]
      rfl
  | .fork l r, p, o, .e, w => by
      have h := flatW_range (.fork l r) o w
      simp only [cap] at h
      show True ↔ _
      rw [show flatB (.fork l r) p o .e = .fnode p o (o + l.cap) (o + l.cap + r.cap) .e
        from rfl, sees_local_fork (by omega)]
      rfl

theorem loc_loc {p : ℕ × ℕ} {a b c : ℕ} (k k' : FKind) :
    (FB.fnode p a b c k).edge (FB.fnode p a b c k') ↔ k.edge k' := by
  simp [FB.edge]

theorem flatB_edge : ∀ (t : Shape) (p : ℕ × ℕ) (o : ℕ) (x y : t.board.B),
    t.board.edge x y ↔ (flatB t p o x).edge (flatB t p o y)
  | .leaf, p, o, k, k' => by
      show Leaf.edge k k' ↔ (FB.lnode p o k).edge (FB.lnode p o k')
      simp [FB.edge]
  | .fork l r, _, o, .old false x, .old false y =>
      (Branch.edge_self (a := pair l.board r.board) false x y).trans (flatB_edge l _ o x y)
  | .fork l r, _, o, .old true x, .old true y =>
      (Branch.edge_self (a := pair l.board r.board) true x y).trans (flatB_edge r _ _ x y)
  | .fork l r, _, o, .old false x, .old true y =>
      iff_of_false (fun ⟨h, _⟩ => Bool.false_ne_true h) (fun e => by
        have h1 := flatB_range l ((o, o + l.cap + r.cap)) o x
        have h2 := flatB_range r ((o, o + l.cap + r.cap)) (o + l.cap) y
        have := FB.edge_lo (show (flatB l _ o x).edge (flatB r _ (o + l.cap) y) from e)
        omega)
  | .fork l r, _, o, .old true x, .old false y =>
      iff_of_false (fun ⟨h, _⟩ => Bool.noConfusion h) (fun e => by
        have h1 := flatB_range r ((o, o + l.cap + r.cap)) (o + l.cap) x
        have h2 := flatB_range l ((o, o + l.cap + r.cap)) o y
        have := FB.edge_lo (show (flatB r _ (o + l.cap) x).edge (flatB l _ o y) from e)
        omega)
  | .fork l r, p, o, .old false x, .x i =>
      iff_of_false (fun h => h) (fun e => by
        have h1 := flatB_range l ((o, o + l.cap + r.cap)) o x
        have := FB.edge_lo (show (flatB l _ o x).edge (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.x i)) from e)
        simp only [FB.lo, FB.hi] at this h1
        have := r.positive
        omega)
  | .fork l r, p, o, .old true x, .x i =>
      iff_of_false (fun h => h) (fun e => by
        have h1 := flatB_range r ((o, o + l.cap + r.cap)) (o + l.cap) x
        have := FB.edge_lo (show (flatB r _ (o + l.cap) x).edge (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.x i)) from e)
        simp only [FB.lo, FB.hi] at this h1
        have := l.positive
        omega)
  | .fork l r, p, o, .x i, .old false x =>
      iff_of_false (fun h => h) (fun e => by
        have h1 := flatB_range l ((o, o + l.cap + r.cap)) o x
        have := FB.edge_lo (show FB.edge (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.x i)) (flatB l _ o x) from e)
        simp only [FB.lo, FB.hi] at this h1
        have := r.positive
        omega)
  | .fork l r, p, o, .x i, .old true x =>
      iff_of_false (fun h => h) (fun e => by
        have h1 := flatB_range r ((o, o + l.cap + r.cap)) (o + l.cap) x
        have := FB.edge_lo (show FB.edge (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.x i)) (flatB r _ (o + l.cap) x) from e)
        simp only [FB.lo, FB.hi] at this h1
        have := l.positive
        omega)
  | .fork l r, p, o, .old false x, .d i =>
      iff_of_false (fun h => h) (fun e => by
        have h1 := flatB_range l ((o, o + l.cap + r.cap)) o x
        have := FB.edge_lo (show (flatB l _ o x).edge (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.d i)) from e)
        simp only [FB.lo, FB.hi] at this h1
        have := r.positive
        omega)
  | .fork l r, p, o, .old true x, .d i =>
      iff_of_false (fun h => h) (fun e => by
        have h1 := flatB_range r ((o, o + l.cap + r.cap)) (o + l.cap) x
        have := FB.edge_lo (show (flatB r _ (o + l.cap) x).edge (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.d i)) from e)
        simp only [FB.lo, FB.hi] at this h1
        have := l.positive
        omega)
  | .fork l r, p, o, .d i, .old false x =>
      iff_of_false (fun h => h) (fun e => by
        have h1 := flatB_range l ((o, o + l.cap + r.cap)) o x
        have := FB.edge_lo (show FB.edge (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.d i)) (flatB l _ o x) from e)
        simp only [FB.lo, FB.hi] at this h1
        have := r.positive
        omega)
  | .fork l r, p, o, .d i, .old true x =>
      iff_of_false (fun h => h) (fun e => by
        have h1 := flatB_range r ((o, o + l.cap + r.cap)) (o + l.cap) x
        have := FB.edge_lo (show FB.edge (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.d i)) (flatB r _ (o + l.cap) x) from e)
        simp only [FB.lo, FB.hi] at this h1
        have := l.positive
        omega)
  | .fork l r, p, o, .old false x, .z =>
      iff_of_false (fun h => h) (fun e => by
        have h1 := flatB_range l ((o, o + l.cap + r.cap)) o x
        have := FB.edge_lo (show (flatB l _ o x).edge (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .z) from e)
        simp only [FB.lo, FB.hi] at this h1
        have := r.positive
        omega)
  | .fork l r, p, o, .old true x, .z =>
      iff_of_false (fun h => h) (fun e => by
        have h1 := flatB_range r ((o, o + l.cap + r.cap)) (o + l.cap) x
        have := FB.edge_lo (show (flatB r _ (o + l.cap) x).edge (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .z) from e)
        simp only [FB.lo, FB.hi] at this h1
        have := l.positive
        omega)
  | .fork l r, p, o, .z, .old false x =>
      iff_of_false (fun h => h) (fun e => by
        have h1 := flatB_range l ((o, o + l.cap + r.cap)) o x
        have := FB.edge_lo (show FB.edge (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .z) (flatB l _ o x) from e)
        simp only [FB.lo, FB.hi] at this h1
        have := r.positive
        omega)
  | .fork l r, p, o, .z, .old true x =>
      iff_of_false (fun h => h) (fun e => by
        have h1 := flatB_range r ((o, o + l.cap + r.cap)) (o + l.cap) x
        have := FB.edge_lo (show FB.edge (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .z) (flatB r _ (o + l.cap) x) from e)
        simp only [FB.lo, FB.hi] at this h1
        have := l.positive
        omega)
  | .fork l r, p, o, .old false x, .e =>
      iff_of_false (fun h => h) (fun e => by
        have h1 := flatB_range l ((o, o + l.cap + r.cap)) o x
        have := FB.edge_lo (show (flatB l _ o x).edge (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .e) from e)
        simp only [FB.lo, FB.hi] at this h1
        have := r.positive
        omega)
  | .fork l r, p, o, .old true x, .e =>
      iff_of_false (fun h => h) (fun e => by
        have h1 := flatB_range r ((o, o + l.cap + r.cap)) (o + l.cap) x
        have := FB.edge_lo (show (flatB r _ (o + l.cap) x).edge (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .e) from e)
        simp only [FB.lo, FB.hi] at this h1
        have := l.positive
        omega)
  | .fork l r, p, o, .e, .old false x =>
      iff_of_false (fun h => h) (fun e => by
        have h1 := flatB_range l ((o, o + l.cap + r.cap)) o x
        have := FB.edge_lo (show FB.edge (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .e) (flatB l _ o x) from e)
        simp only [FB.lo, FB.hi] at this h1
        have := r.positive
        omega)
  | .fork l r, p, o, .e, .old true x =>
      iff_of_false (fun h => h) (fun e => by
        have h1 := flatB_range r ((o, o + l.cap + r.cap)) (o + l.cap) x
        have := FB.edge_lo (show FB.edge (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .e) (flatB r _ (o + l.cap) x) from e)
        simp only [FB.lo, FB.hi] at this h1
        have := l.positive
        omega)
  | .fork l r, p, o, .x i, .x j => (loc_loc (p := p) (a := o) (b := o + l.cap)
      (c := o + l.cap + r.cap) (.x i) (.x j)).symm
  | .fork l r, p, o, .x i, .d j => (loc_loc (p := p) (a := o) (b := o + l.cap)
      (c := o + l.cap + r.cap) (.x i) (.d j)).symm
  | .fork l r, p, o, .x i, .z => (loc_loc (p := p) (a := o) (b := o + l.cap)
      (c := o + l.cap + r.cap) (.x i) .z).symm
  | .fork l r, p, o, .x i, .e => (loc_loc (p := p) (a := o) (b := o + l.cap)
      (c := o + l.cap + r.cap) (.x i) .e).symm
  | .fork l r, p, o, .d i, .x j => (loc_loc (p := p) (a := o) (b := o + l.cap)
      (c := o + l.cap + r.cap) (.d i) (.x j)).symm
  | .fork l r, p, o, .d i, .d j => (loc_loc (p := p) (a := o) (b := o + l.cap)
      (c := o + l.cap + r.cap) (.d i) (.d j)).symm
  | .fork l r, p, o, .d i, .z => (loc_loc (p := p) (a := o) (b := o + l.cap)
      (c := o + l.cap + r.cap) (.d i) .z).symm
  | .fork l r, p, o, .d i, .e => (loc_loc (p := p) (a := o) (b := o + l.cap)
      (c := o + l.cap + r.cap) (.d i) .e).symm
  | .fork l r, p, o, .z, .x j => (loc_loc (p := p) (a := o) (b := o + l.cap)
      (c := o + l.cap + r.cap) .z (.x j)).symm
  | .fork l r, p, o, .z, .d j => (loc_loc (p := p) (a := o) (b := o + l.cap)
      (c := o + l.cap + r.cap) .z (.d j)).symm
  | .fork l r, p, o, .z, .z => (loc_loc (p := p) (a := o) (b := o + l.cap)
      (c := o + l.cap + r.cap) .z .z).symm
  | .fork l r, p, o, .z, .e => (loc_loc (p := p) (a := o) (b := o + l.cap)
      (c := o + l.cap + r.cap) .z .e).symm
  | .fork l r, p, o, .e, .x j => (loc_loc (p := p) (a := o) (b := o + l.cap)
      (c := o + l.cap + r.cap) .e (.x j)).symm
  | .fork l r, p, o, .e, .d j => (loc_loc (p := p) (a := o) (b := o + l.cap)
      (c := o + l.cap + r.cap) .e (.d j)).symm
  | .fork l r, p, o, .e, .z => (loc_loc (p := p) (a := o) (b := o + l.cap)
      (c := o + l.cap + r.cap) .e .z).symm
  | .fork l r, p, o, .e, .e => (loc_loc (p := p) (a := o) (b := o + l.cap)
      (c := o + l.cap + r.cap) .e .e).symm

theorem flatB_inj : ∀ (t : Shape) (p : ℕ × ℕ) (o : ℕ) (x y : t.board.B),
    flatB t p o x = flatB t p o y → x = y
  | .leaf, p, o, k, k', h => by
      change FB.lnode p o k = FB.lnode p o k' at h
      injection h
  | .fork l r, _, o, .old false x, .old false y, h => by
      rw [flatB_inj l _ o x y h]
  | .fork l r, _, o, .old true x, .old true y, h => by
      rw [flatB_inj r _ _ x y h]
  | .fork l r, _, o, .old false x, .old true y, h => by
      have h1 := flatB_range l ((o, o + l.cap + r.cap)) o x
      have h2 := flatB_range r ((o, o + l.cap + r.cap)) (o + l.cap) y
      have := congrArg FB.lo (show flatB l _ o x = flatB r _ (o + l.cap) y from h)
      omega
  | .fork l r, _, o, .old true x, .old false y, h => by
      have h1 := flatB_range r ((o, o + l.cap + r.cap)) (o + l.cap) x
      have h2 := flatB_range l ((o, o + l.cap + r.cap)) o y
      have := congrArg FB.lo (show flatB r _ (o + l.cap) x = flatB l _ o y from h)
      omega
  | .fork l r, p, o, .old false x, .x i, h => by
      have h1 := flatB_range l ((o, o + l.cap + r.cap)) o x
      have := congrArg FB.hi (show flatB l _ o x = (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.x i)) from h)
      simp only [FB.hi] at this h1
      have := r.positive
      omega
  | .fork l r, p, o, .old true x, .x i, h => by
      have h1 := flatB_range r ((o, o + l.cap + r.cap)) (o + l.cap) x
      have := congrArg FB.lo (show flatB r _ (o + l.cap) x = (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.x i)) from h)
      simp only [FB.lo] at this h1
      have := l.positive
      omega
  | .fork l r, p, o, .x i, .old false x, h => by
      have h1 := flatB_range l ((o, o + l.cap + r.cap)) o x
      have := congrArg FB.hi (show (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.x i)) = flatB l _ o x from h)
      simp only [FB.hi] at this h1
      have := r.positive
      omega
  | .fork l r, p, o, .x i, .old true x, h => by
      have h1 := flatB_range r ((o, o + l.cap + r.cap)) (o + l.cap) x
      have := congrArg FB.lo (show (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.x i)) = flatB r _ (o + l.cap) x from h)
      simp only [FB.lo] at this h1
      have := l.positive
      omega
  | .fork l r, p, o, .old false x, .d i, h => by
      have h1 := flatB_range l ((o, o + l.cap + r.cap)) o x
      have := congrArg FB.hi (show flatB l _ o x = (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.d i)) from h)
      simp only [FB.hi] at this h1
      have := r.positive
      omega
  | .fork l r, p, o, .old true x, .d i, h => by
      have h1 := flatB_range r ((o, o + l.cap + r.cap)) (o + l.cap) x
      have := congrArg FB.lo (show flatB r _ (o + l.cap) x = (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.d i)) from h)
      simp only [FB.lo] at this h1
      have := l.positive
      omega
  | .fork l r, p, o, .d i, .old false x, h => by
      have h1 := flatB_range l ((o, o + l.cap + r.cap)) o x
      have := congrArg FB.hi (show (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.d i)) = flatB l _ o x from h)
      simp only [FB.hi] at this h1
      have := r.positive
      omega
  | .fork l r, p, o, .d i, .old true x, h => by
      have h1 := flatB_range r ((o, o + l.cap + r.cap)) (o + l.cap) x
      have := congrArg FB.lo (show (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.d i)) = flatB r _ (o + l.cap) x from h)
      simp only [FB.lo] at this h1
      have := l.positive
      omega
  | .fork l r, p, o, .old false x, .z, h => by
      have h1 := flatB_range l ((o, o + l.cap + r.cap)) o x
      have := congrArg FB.hi (show flatB l _ o x = (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .z) from h)
      simp only [FB.hi] at this h1
      have := r.positive
      omega
  | .fork l r, p, o, .old true x, .z, h => by
      have h1 := flatB_range r ((o, o + l.cap + r.cap)) (o + l.cap) x
      have := congrArg FB.lo (show flatB r _ (o + l.cap) x = (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .z) from h)
      simp only [FB.lo] at this h1
      have := l.positive
      omega
  | .fork l r, p, o, .z, .old false x, h => by
      have h1 := flatB_range l ((o, o + l.cap + r.cap)) o x
      have := congrArg FB.hi (show (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .z) = flatB l _ o x from h)
      simp only [FB.hi] at this h1
      have := r.positive
      omega
  | .fork l r, p, o, .z, .old true x, h => by
      have h1 := flatB_range r ((o, o + l.cap + r.cap)) (o + l.cap) x
      have := congrArg FB.lo (show (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .z) = flatB r _ (o + l.cap) x from h)
      simp only [FB.lo] at this h1
      have := l.positive
      omega
  | .fork l r, p, o, .old false x, .e, h => by
      have h1 := flatB_range l ((o, o + l.cap + r.cap)) o x
      have := congrArg FB.hi (show flatB l _ o x = (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .e) from h)
      simp only [FB.hi] at this h1
      have := r.positive
      omega
  | .fork l r, p, o, .old true x, .e, h => by
      have h1 := flatB_range r ((o, o + l.cap + r.cap)) (o + l.cap) x
      have := congrArg FB.lo (show flatB r _ (o + l.cap) x = (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .e) from h)
      simp only [FB.lo] at this h1
      have := l.positive
      omega
  | .fork l r, p, o, .e, .old false x, h => by
      have h1 := flatB_range l ((o, o + l.cap + r.cap)) o x
      have := congrArg FB.hi (show (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .e) = flatB l _ o x from h)
      simp only [FB.hi] at this h1
      have := r.positive
      omega
  | .fork l r, p, o, .e, .old true x, h => by
      have h1 := flatB_range r ((o, o + l.cap + r.cap)) (o + l.cap) x
      have := congrArg FB.lo (show (FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .e) = flatB r _ (o + l.cap) x from h)
      simp only [FB.lo] at this h1
      have := l.positive
      omega
  | .fork l r, p, o, .x i, .x j, h => by
      cases (FB.fnode.inj (show FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.x i) =
        FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.x j) from h)).2.2.2.2
      rfl
  | .fork l r, p, o, .x i, .d j, h => by
      cases (FB.fnode.inj (show FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.x i) =
        FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.d j) from h)).2.2.2.2
  | .fork l r, p, o, .x i, .z, h => by
      cases (FB.fnode.inj (show FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.x i) =
        FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .z from h)).2.2.2.2
  | .fork l r, p, o, .x i, .e, h => by
      cases (FB.fnode.inj (show FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.x i) =
        FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .e from h)).2.2.2.2
  | .fork l r, p, o, .d i, .x j, h => by
      cases (FB.fnode.inj (show FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.d i) =
        FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.x j) from h)).2.2.2.2
  | .fork l r, p, o, .d i, .d j, h => by
      cases (FB.fnode.inj (show FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.d i) =
        FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.d j) from h)).2.2.2.2
      rfl
  | .fork l r, p, o, .d i, .z, h => by
      cases (FB.fnode.inj (show FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.d i) =
        FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .z from h)).2.2.2.2
  | .fork l r, p, o, .d i, .e, h => by
      cases (FB.fnode.inj (show FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.d i) =
        FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .e from h)).2.2.2.2
  | .fork l r, p, o, .z, .x j, h => by
      cases (FB.fnode.inj (show FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .z =
        FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.x j) from h)).2.2.2.2
  | .fork l r, p, o, .z, .d j, h => by
      cases (FB.fnode.inj (show FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .z =
        FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.d j) from h)).2.2.2.2
  | .fork l r, p, o, .z, .z, _ => rfl
  | .fork l r, p, o, .z, .e, h => by
      cases (FB.fnode.inj (show FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .z =
        FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .e from h)).2.2.2.2
  | .fork l r, p, o, .e, .x j, h => by
      cases (FB.fnode.inj (show FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .e =
        FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.x j) from h)).2.2.2.2
  | .fork l r, p, o, .e, .d j, h => by
      cases (FB.fnode.inj (show FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .e =
        FB.fnode p o (o + l.cap) (o + l.cap + r.cap) (.d j) from h)).2.2.2.2
  | .fork l r, p, o, .e, .z, h => by
      cases (FB.fnode.inj (show FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .e =
        FB.fnode p o (o + l.cap) (o + l.cap + r.cap) .z from h)).2.2.2.2
  | .fork l r, p, o, .e, .e, _ => rfl

theorem flatW_inj : ∀ (t : Shape) (o : ℕ) (x y : t.board.W), flatW t o x = flatW t o y → x = y
  | .leaf, o, b, b', h => by
      change (⟨o, b⟩ : FW) = ⟨o, b'⟩ at h
      injection h
  | .fork l r, o, ⟨false, x⟩, ⟨false, y⟩, h => by
      rw [flatW_inj l o x y h]
  | .fork l r, o, ⟨true, x⟩, ⟨true, y⟩, h => by
      rw [flatW_inj r _ x y h]
  | .fork l r, o, ⟨false, x⟩, ⟨true, y⟩, h => by
      have h1 := flatW_range l o x
      have h2 := flatW_range r (o + l.cap) y
      have := congrArg FW.q (show flatW l o x = flatW r (o + l.cap) y from h)
      omega
  | .fork l r, o, ⟨true, x⟩, ⟨false, y⟩, h => by
      have h1 := flatW_range r (o + l.cap) x
      have h2 := flatW_range l o y
      have := congrArg FW.q (show flatW r (o + l.cap) x = flatW l o y from h)
      omega

end Lax334601Proofs.CW7.Flat
