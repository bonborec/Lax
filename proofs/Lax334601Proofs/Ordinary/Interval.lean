import Lax334601Proofs.Ordinary.Locate

/-!
The interval from `X` up to `Y` found by Lemma locate, the representatives of the four
roles, and the fact that roles are told apart by the absent probes of block `K`.
-/

namespace Lax334601Proofs.CW7.Ordinary

set_option autoImplicit false

open Vertex

variable {B : ℕ} {A : Board} {J : Jobs}

/-- A chain from `X` up to `Y` with a block `I` full at `X` and a block `K` absent at `Y`. -/
structure Setting (B : ℕ) (A : Board) (J : Jobs) where
  c : Chain (adj (B := B) (A := A) (J := J)) Label
  I : Fin B
  K : Fin B
  fullI : Full (c.P 0) I
  absentK : Absent (c.P c.m) K
  IK : I < K

namespace Setting

variable (S : Setting B A J)

def r1 : V B A J := (S.I, .u1)
def r2 : V B A J := (S.I, .u2)
def r3 : V B A J := (S.I, .probe 0)
def r4 : V B A J := (S.I, .u4)

@[simp] theorem r1_role : S.r1.2.role = .one := rfl
@[simp] theorem r2_role : S.r2.2.role = .two := rfl
@[simp] theorem r3_role : S.r3.2.role = .three := rfl
@[simp] theorem r4_role : S.r4.2.role = .four := rfl

theorem present_I {t : ℕ} (ht : t ≤ S.c.m) (v : Loc A J) : S.c.P t (S.I, v) :=
  S.c.mono (Nat.zero_le t) ht (S.fullI v)

theorem pr1 {t : ℕ} (ht : t ≤ S.c.m) : S.c.P t S.r1 := S.present_I ht _
theorem pr2 {t : ℕ} (ht : t ≤ S.c.m) : S.c.P t S.r2 := S.present_I ht _
theorem pr3 {t : ℕ} (ht : t ≤ S.c.m) : S.c.P t S.r3 := S.present_I ht _
theorem pr4 {t : ℕ} (ht : t ≤ S.c.m) : S.c.P t S.r4 := S.present_I ht _

theorem absent_K {t : ℕ} (ht : t ≤ S.c.m) (v : Loc A J) : ¬ S.c.P t (S.K, v) :=
  S.c.absent ht le_rfl (S.absentK v)

theorem sep' {t : ℕ} (ht : t ≤ S.c.m) {x y z : V B A J} (hx : S.c.P t x) (hy : S.c.P t y)
    (hz : ¬ S.c.P t z) (h : ¬ (adj x z ↔ adj y z)) : S.c.l t x ≠ S.c.l t y := by
  by_cases e : adj x z
  · exact S.c.sep ht hx hy hz e (fun e' => h ⟨fun _ => e', fun _ => e⟩)
  · have e' : adj y z := by
      by_contra e'
      exact h ⟨fun e'' => absurd e'' e, fun e'' => absurd e'' e'⟩
    exact fun eq => S.c.sep ht hy hx hz e' e eq.symm

theorem role_probe : ∀ r r' : Role, r ≠ r' → ∃ p : Fin 7, probeReads p r ≠ probeReads p r' := by
  decide

/-- Vertices of different roles before block `K` have different labels. -/
theorem roles {t : ℕ} (ht : t ≤ S.c.m) {x y : V B A J} (hx : S.c.P t x) (hy : S.c.P t y)
    (bx : x.1 < S.K) (bY : y.1 < S.K) (hr : x.2.role ≠ y.2.role) : S.c.l t x ≠ S.c.l t y := by
  obtain ⟨p, hp⟩ := role_probe _ _ hr
  refine S.sep' ht hx hy (S.absent_K ht (.probe p)) ?_
  obtain ⟨i, v⟩ := x
  obtain ⟨j, w⟩ := y
  rw [adj_earlier' bx rfl, adj_earlier' bY rfl]
  exact fun iff => hp (Bool.eq_iff_iff.mpr iff)

end Setting

end Lax334601Proofs.CW7.Ordinary
