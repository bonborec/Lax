import Lax334601Proofs.CW7.Early

/-! Detaching e and z and choosing the two red classes. -/
namespace Lax334601Proofs.CW7.Branch
set_option autoImplicit false
open Vertex Early

variable {a : Bool → Board} {J : Jobs} {S : J.V → Prop}

abbrev Row (t : Early) (S : J.V → Prop) := Good (Adj (a := a)) (t.active S) t.mark

theorem row_zero (g : Feasible (board a) J S) : Row (a := a) start S := by
  obtain ⟨l,t,r⟩ := g
  have sub : ∀ x, active (a := a) start S x → keep S x := by
    rintro (_|_|_) hx <;> trivial
  have out (x : V a J) : start.mark x = output x := by
    rcases x with (x|⟨i,w⟩|v)
    · cases x <;> rfl
    · cases i <;> rfl
    · rfl
  refine ⟨_,t.pull (f := id) Function.injective_id sub (fun _ _ _ _ => Iff.rfl),?_⟩
  intro x y hx hy e
  rw [out,out]
  exact r (sub _ hx) (sub _ hy) e

theorem detach_e (j : Several J S) (g : Row (a := a) start S) : Row (a := a) guard S := by
  obtain ⟨q⟩ := g.last (start.live j).many
  obtain ⟨r,k⟩ := flat j q
  have p := path_link j q (by intro h; cases h) k
  have hz : start.active (a := a) S zz := fun e => by cases e
  have z : q.side zz = r := partial_link j q (fun h => by cases h) k true hz rfl rfl
    (fun h => Bool.false_ne_true h.symm)
  have cut : q.side ee ≠ q.side zz := by
    intro h
    apply q.flat_false (i := r)
    rintro (v|⟨i,w⟩|u) hv
    · cases v with
      | old i v => exact k.body _ _
      | x i => exact (path_stays j q i).1.trans p
      | d i => exact (path_stays j q i).2.trans p
      | z => exact z
      | e => exact h.trans z
    · exact k.clock _ _
    · exact k.work _ hv
  have only (x : V a J) (hx : start.active S x) (eq : q.lab x = q.lab zz) : x = zz := by
    have e := (q.cross (x := ee) rfl hz trivial cut).2 (u := ee) rfl hx rfl eq
    have c := q.ref hx hz eq
    rcases x with (x|⟨i,w⟩|v)
    · cases x <;> first | rfl | exact False.elim e
    · cases i <;> exact False.elim ((by decide : (4 : Color) ≠ 1) c)
    · exact False.elim e
  have sub : ∀ x, active (a := a) guard S x → start.active S x := by
    rintro (v|_|_) h
    · cases v <;> trivial
    · trivial
    · exact h
  have keepmark : ∀ x : V a J, x ≠ zz → guard.mark x = start.mark x := by
    rintro (v|⟨i,w⟩|_) h
    · cases v <;> first | rfl | exact False.elim (h rfl)
    · cases i <;> rfl
    · rfl
  apply q.step sub
  intro x y hx hy eq
  by_cases a1 : x = zz
  · subst x
    rw [only y (sub _ hy) eq.symm]
  have a2 : y ≠ zz := by intro e; subst y; exact a1 (only x (sub _ hx) eq)
  rw [keepmark _ a1,keepmark _ a2]
  exact q.ref (sub _ hx) (sub _ hy) eq

theorem detach_z (j : Several J S) (g : Row (a := a) guard S) : Row (a := a) path S := by
  obtain ⟨q⟩ := g.last (guard.live j).many
  obtain ⟨r,k⟩ := flat j q
  have p := path_link j q (by intro h; cases h) k
  have hz : guard.active (a := a) S zz := fun e => by cases e
  have cut : q.side zz ≠ r := by
    intro h
    apply q.flat_false (i := r)
    rintro (v|⟨i,w⟩|u) hv
    · cases v with
      | old i v => exact k.body _ _
      | x i => exact (path_stays j q i).1.trans p
      | d i => exact (path_stays j q i).2.trans p
      | z => exact h
      | e => cases (show guard = start from hv)
    · exact k.clock _ _
    · exact k.work _ hv
  have diff (u : (a false).W) (w : (a true).W) :
      q.lab (wall false u) ≠ q.lab (wall true w) := by
    intro eq
    have e : Adj (a := a) (J := J) zz (wall true w) :=
      (q.cross hz (y := wall false u) trivial rfl (fun h => cut (h.trans (k.clock _ _)))).2
        hz trivial rfl eq.symm
    exact Bool.false_ne_true e.symm
  have sub : ∀ x, active (a := a) path S x → guard.active S x := by
    rintro (v|_|_) h
    · cases v <;> trivial
    · trivial
    · exact h
  have read (x : V a J) (hx : path.active S x) :
      path.mark x = if q.lab x = q.lab (w0 true) then 3 else guard.mark x := by
    have full := (q.full (guard.live j) (x := w0 false) (y := w0 true)
      trivial trivial rfl rfl (diff _ _)).2
    split
    next eq =>
      have c : guard.mark x = 4 := q.ref (y := w0 true) (sub _ hx) trivial eq
      rcases x with (x|⟨i,w⟩|v)
      · cases x with
        | old i v =>
          change paint ((a i).hue v) = 4 at c
          revert c; cases (a i).hue v <;> intro c <;> exact (absurd c (by decide))
        | _ => exact absurd c (by simp [mark])
      · cases i
        · exact False.elim (diff _ _ eq)
        · rfl
      · change (J.col v).elim 5 paint = 4 at c
        revert c
        cases J.col v with
        | none => exact fun e => absurd e (by decide)
        | some b => cases b <;> exact fun e => absurd e (by decide)
    next neq =>
      rcases x with (x|⟨i,w⟩|v)
      · cases x <;> rfl
      · cases i
        · rfl
        · rcases full (wall true w) trivial rfl with h|h
          · exact (diff _ _ h.symm).elim
          · exact (neq h).elim
      · rfl
  apply q.step sub
  intro x y hx hy eq
  rw [read x hx,read y hy,eq,q.ref (sub _ hx) (sub _ hy) eq]

end Lax334601Proofs.CW7.Branch
