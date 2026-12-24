import Lax334601Proofs.CW7.Red

/-!
The fourth row. An intact blue class is impossible. The clocks therefore
stay intact individually, but must be on opposite sides. Inside each child,
the adjacency bit to the opposite clock recovers the auxiliary outputs.
-/
namespace Lax334601Proofs.CW7.Branch
set_option autoImplicit false
open Vertex Early

variable {a : Bool → Board} {J : Jobs} {S : J.V → Prop}

namespace Routed
variable {p : V a J → Bool} (k : Routed p) (j : Several J S)
  (q : Cut Adj (left S) (routeMark p))
include k j q

theorem split_blue : ¬ q.Intact 1 := by
  intro h
  obtain ⟨r,g⟩ := (k.frame j).flat q j (blue p) h
  apply q.flat_false (i := r)
  rintro (v|⟨i,w⟩|u) hv
  · cases v with
    | old i v => exact g.body _ _
    | _ => exact False.elim hv
  · exact g.clock _ _
  · exact g.work _ hv

theorem unsplit (c : Color) (h : c ≠ 1) : q.Intact c :=
  (q.either (k.live j) h).resolve_right (k.split_blue j q)

theorem one_clock (i) (w : (a i).W) : q.side (wall i w) = q.side (w0 i) := by
  by_cases e : w = (a i).w
  · subst w; rfl
  by_contra hn
  have adj : Adj (J := J) (a := a) (wall i w) (w0 i) := by
    change (⟨i,w⟩ : Wall a) ≠ ⟨i,(a i).w⟩
    simp [e]
  have h := k.unsplit j q (routeMark p (w0 i)) (by
    cases i
    · exact (by decide : (4 : Color) ≠ 1)
    · exact (by decide : (3 : Color) ≠ 1))
  have f := k.frame j
  exact (q.cross (f.clock _ _) (f.clock _ _) adj hn).1
    (h (f.clock _ _) (f.clock _ _) (f.common i w) rfl)

theorem body_side (i) (v : (a i).B) : q.side (old i v) = q.side (w0 i) := by
  obtain ⟨w,h⟩ := (k.frame j).anchor q i v
  exact h.trans (k.one_clock j q _ w)

theorem job_side (v) (hv : S v) : ∃ i, q.side (job v) = q.side (w0 i) := by
  have f := k.frame j
  obtain ⟨u,hu,eq,cu⟩ := j.meet (fun x => q.side (job x)) (f.job_edge q j) v hv false
  let i := p (job u)
  have m : routeMark p (job u) = red i := if_pos ((path.together false).work _ hu cu)
  obtain ⟨d,hd,md⟩ := k.spare_at i
  have g : q.Intact (red i) := k.unsplit j q _ (by generalize i = b; cases b <;> decide)
  refine ⟨i,eq.symm.trans ?_⟩
  exact q.stayL (f.work _ hu) (f.clock _ _) (f.body _ _)
    (show J.col u ≠ none by simp [cu]) (by rw [other_old,hd]; decide)
    (g (f.body _ _) (f.work _ hu) md m)

theorem opposite : q.side (w0 false) ≠ q.side (w0 true) := by
  intro e
  have same (i) : q.side (w0 i) = q.side (w0 true) := by cases i; exact e; rfl
  apply q.flat_false (i := q.side (w0 true))
  rintro (v|⟨i,w⟩|u) hv
  · cases v with
    | old i v => exact (k.body_side j q i v).trans (same i)
    | _ => exact False.elim hv
  · exact (k.one_clock j q _ w).trans (same _)
  · obtain ⟨i,ei⟩ := k.job_side j q _ hv
    exact ei.trans (same i)

end Routed

/-- Child embedding. -/
def take (a : Bool → Board) (i : Bool) : Vertex (a i) J → V a J
  | .body v => old i v
  | .wall w => wall i w
  | .job u => job u

theorem take_inj (i) : Function.Injective (take (J := J) a i) := by
  rintro (v|w|u) (v'|w'|u') h <;> unfold take at h <;> cases h <;> rfl

theorem take_adj (i) (x y : Vertex (a i) J) :
    Vertex.adj x y ↔ Adj (take a i x) (take a i y) := by
  rcases x with (v|w|u) <;> rcases y with (v'|w'|u') <;> try rfl
  · exact (old_edge _ _ _).symm
  · exact (old_wall (J := J) _ _ _).symm
  · exact (old_wall (J := J) _ _ _).symm
  · change (w ≠ w' ↔ (⟨i,w⟩ : Wall a) ≠ ⟨i,w'⟩)
    simp

def forget (c : Color) : Color := if c = 2 then 0 else c

theorem coarse (p : V a J → Bool) (i) (x : Vertex (a i) J) :
    forget (routeMark p (take a i x)) = path.mark (take a i x) := by
  unfold routeMark
  split
  next h => rw [h]; cases p (take a i x) <;> rfl
  next =>
    apply if_neg
    rcases x with (v|w|u)
    · change paint ((a i).hue v) ≠ 2
      cases (a i).hue v <;> decide
    · change path.wm i ≠ 2
      cases i <;> decide
    · change (J.col u).elim 5 paint ≠ 2
      cases J.col u with
      | none => decide
      | some b => cases b <;> decide

open Classical in
noncomputable def decode (c : Color) (link : Prop) : Color :=
  if c = 3 then 4 else if link then c else if c = 0 then 2 else if c = 1 then 3 else c

theorem read_child (p : V a J → Bool) (i) (x : Vertex (a i) J) :
    output x = decode (forget (routeMark p (take a i x))) (Adj (take a i x) (w0 (!i))) := by
  rw [coarse]
  rcases x with (v|w|u)
  · change (if (a i).aux v then auxPaint ((a i).hue v) else paint ((a i).hue v)) =
      decode (paint ((a i).hue v)) (Adj (a := a) (J := J) (old i v) (wall (!i) (a (!i)).w))
    rw [old_other]
    cases (a i).aux v <;> cases (a i).hue v <;> simp [decode,paint,auxPaint]
  · change (4 : Color) = decode (path.wm i) _
    cases i <;> simp [decode,wm]
  · change (J.col u).elim 5 paint = decode ((J.col u).elim 5 paint) (J.col u ≠ none)
    cases J.col u with
    | none => simp [decode]
    | some b => cases b <;> simp [decode,paint]

namespace Routed

variable {p : V a J → Bool} (k : Routed p) (j : Several J S)
  (q : Cut Adj (left S) (routeMark p))
include k j q

theorem child (i : Bool) :
    Feasible (a i) J (fun v => S v ∧ q.side (job v) = q.side (w0 i)) := by
  let Q : Vertex (a i) J → Prop :=
    keep (fun v => S v ∧ q.side (job v) = q.side (w0 i))
  have sub : ∀ x, Q x → left S (take a i x) := by
    rintro (v|w|u) h
    · trivial
    · trivial
    · exact (show S u ∧ _ from h).1
  have side (x) (hx : Q x) : q.side (take a i x) = q.side (w0 i) := by
    rcases x with (v|w|u)
    · exact k.body_side j q _ _
    · exact k.one_clock j q _ _
    · exact (show S u ∧ _ from hx).2
  have ne : q.side (w0 i) ≠ q.side (w0 (!i)) := by
    cases i
    · exact k.opposite j q
    · exact (k.opposite j q).symm
  have see (x y) (hx : Q x) (hy : Q y) (e : q.lab (take a i x) = q.lab (take a i y))
      (link : Adj (take a i x) (w0 (!i))) : Adj (take a i y) (w0 (!i)) :=
    (q.cross (sub _ hx) ((k.frame j).clock (!i) (a (!i)).w) link
      (fun h => ne ((side _ hx).symm.trans h))).2 (sub _ hy) ((k.frame j).clock _ _) e.symm rfl
  have g : Good Adj (left S) q.lab := ⟨_,q.tree,fun _ _ _ _ h => h⟩
  apply g.pull (take_inj i) sub (fun x y _ _ => take_adj i x y)
  intro x y hx hy e
  have same := q.ref (sub _ hx) (sub _ hy) e
  have bit := propext (Iff.intro (see _ _ hx hy e) (see _ _ hy hx e.symm))
  rw [read_child p i x,read_child p i y,bit,same]

end Routed

/-- Two or more jobs must partition by whole components between the children.
The auxiliary vertex domain may contain arbitrary inactive vertices. -/
theorem separate (j : Several J S) (g : Feasible (board a) J S) :
    ∃ t : J.V → Bool, (∀ v u, S v → S u → J.edge v u → t v = t u) ∧
      ∀ i, Feasible (a i) J (fun v => S v ∧ t v = i) := by
  obtain ⟨p,h,c⟩ := detach_path j (detach_z j (detach_e j (row_zero g)))
  obtain ⟨q⟩ := c.last (h.live j).many
  let t (v : J.V) := decide (q.side (job v) = q.side (w0 true))
  have eq (v) (hv : S v) (i) : t v = i ↔ q.side (job v) = q.side (w0 i) := by
    obtain ⟨b,hb⟩ := h.job_side j q v hv
    have ne := h.opposite j q
    unfold t
    rw [hb]
    cases i <;> cases b <;> simp [ne,Ne.symm ne]
  refine ⟨t,?_,?_⟩
  · intro v u hv hu e
    unfold t
    rw [(h.frame j).job_edge q j v u hv hu e]
  · intro i
    have same : (fun v => S v ∧ t v = i) = (fun v => S v ∧ q.side (job v) = q.side (w0 i)) := by
      funext v
      exact propext (and_congr_right (fun hv => eq v hv i))
    rw [same]
    exact h.child j q i

end Lax334601Proofs.CW7.Branch
