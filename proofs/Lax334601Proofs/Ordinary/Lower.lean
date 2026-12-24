import Lax334601Proofs.Ordinary.Force
import Lax334601Proofs.Ordinary.Upper

/-!
The necessity direction for the ordinary graph: a seven-label tree of the graph with at least
228 blocks restricts, at the union bringing in a whole selected block, to a seven-label tree of
the prescribed graph with the six prescribed outputs.
-/

namespace Lax334601Proofs.CW7.Ordinary

set_option autoImplicit false

open Vertex

variable {B : ℕ} {A : Board}

theorem adj_hv {J : Jobs} {i : Fin B} (x y : Vertex A J) :
    adj ((i, .hv x) : V B A J) (i, .hv y) ↔ Vertex.adj x y := by
  rw [adj_same]; cases x <;> cases y <;> rfl

theorem _root_.Lax334601Proofs.CW7.Chain.arrival_unique {V L : Type} {E : Rel V} (c : Chain E L) {t t' : ℕ} (ht : t < c.m)
    (ht' : t' < c.m) {x : V} (h : c.Q t x) (h' : c.Q t' x) : t = t' := by
  by_contra n
  rcases lt_or_gt_of_ne n with l | l
  · exact c.disj t' ht' x (c.mono l ht'.le (c.new_succ ht h)) h'
  · exact c.disj t ht x (c.mono l ht.le (c.new_succ ht' h')) h

/-- **Necessity for the ordinary graph.** -/
theorem lower {X : Type} [Nonempty X] (F : Tasks X) (pr : X → Pair F.J)
    (own : ∀ a, F.owner (pr a).r = a) (sA : A.Symm) (sJ : F.J.Symm)
    (cnbr : ∀ v, F.J.col v = none → ∃ w, F.J.edge v w ∧ F.J.col w ≠ none)
    (hB : 228 ≤ B) {l : V B A F.J → Label} (t : Tree adj (fun _ => True) l) :
    Feasible A F.J (fun _ => True) := by
  classical
  obtain ⟨c, I, K, fI, aK, Sel, hSel, hs⟩ := locate sA sJ cnbr hB t
  obtain ⟨s0, ms0⟩ : Sel.Nonempty := Finset.card_pos.mp (by omega)
  let S : Setting B A F.J := ⟨c, I, K, fI, aK, (hs s0 ms0).2.2.1.trans (hs s0 ms0).2.2.2⟩
  obtain ⟨s, ms, good⟩ := S.exception sA sJ pr Sel hSel hs
  obtain ⟨as, fs, Is, sK⟩ := hs s ms
  have comp : ∀ a, ∃ t, S.Comp ((pr a).red s) ((pr a).blue s) t := fun a =>
    S.comp_exists (as _) (fs _) (fs _)
  have frc : ∀ a t, S.Comp ((pr a).red s) ((pr a).blue s) t → _ := fun a t h =>
    S.force sA sJ (pr a) Is sK h (good a t h)
  obtain ⟨a0⟩ := ‹Nonempty X›
  obtain ⟨t0, c0⟩ := comp a0
  obtain ⟨qW0, qB0, -, -, lam, inj, labs⟩ := frc a0 t0 c0
  -- every item arrives at the union bringing in the clock
  have items : ∀ a, S.c.Q t0 ((pr a).red s) ∧ ∀ u u', F.J.edge u u' →
      S.c.Q t0 (s, .hv (.job u)) → S.c.Q t0 (s, .hv (.job u')) := by
    intro a
    obtain ⟨ta, ca⟩ := comp a
    obtain ⟨qWa, -, qra, cla, -⟩ := frc a ta ca
    have e := S.c.arrival_unique c0.1 ca.1 (qW0 A.w) (qWa A.w)
    subst e
    exact ⟨qra, cla⟩
  have jobs : ∀ u, S.c.Q t0 (s, .hv (.job u)) := by
    intro u
    let a := F.owner u
    have inv : ∀ v w, F.owner v = a → F.owner w = a → F.J.edge v w →
        decide (S.c.Q t0 (s, .hv (.job v))) = decide (S.c.Q t0 (s, .hv (.job w))) :=
      fun v w _ _ e => decide_eq_decide.mpr
        ⟨(items a).2 v w e, (items a).2 w v (sJ v w e)⟩
    have h1 := F.connected a _ inv u rfl
    have h2 := F.connected a _ inv (pr a).r (own a)
    have h3 : decide (S.c.Q t0 (s, .hv (.job (pr a).r))) = true := decide_eq_true (items a).1
    exact of_decide_eq_true (h1.trans (h2.symm.trans h3))
  have all : ∀ x : Vertex A F.J, S.c.Q t0 (s, .hv x) := by
    intro x
    cases x with
    | body b => exact qB0 b
    | wall w => exact qW0 w
    | job u => exact jobs u
  refine ⟨S.c.l (t0 + 1) ∘ fun x => ((s, .hv x) : V B A F.J), ?_, ?_⟩
  · exact (S.c.tree t0 c0.1).pull (fun x y e => by simpa using e) (fun x _ => all x)
      (fun x y _ _ => (adj_hv x y).symm)
  · intro x y _ _ e
    simp only [Function.comp] at e
    rw [labs x (all x), labs y (all y)] at e
    exact inj e

end Lax334601Proofs.CW7.Ordinary
