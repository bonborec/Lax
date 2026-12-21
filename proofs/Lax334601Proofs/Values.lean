import Lax334601Proofs.Enumerate

namespace Lax334601Proofs.Machine
open Lax334601.ThreePartition Lax334601.CliqueWidth17Hard
variable {α β γ : Type} {X : Context α} {Y : Context β} {Z : Context γ}
  {a : α → Instance} {f g : α → ℕ} {π : β → α}
open Body Vertex Role Reduction Atom
attribute [local irreducible] Reduction.output
variable {V U T : Type}

/-- Finite data chosen by calculable tests, such as a role or a list of
roles. A case split may duplicate code, but only a fixed number of times. -/
inductive Cases (X : Context α) : (α → V) → Prop
  | fixed (v : V) : Cases X (fun _ => v)
  | choose {p : α → Prop} [dec : DecidablePred p] {x y : α → V}
      (h : Test X p) (hx : Cases X x) (hy : Cases X y) :
      Cases X (fun b => if p b then x b else y b)

variable {v : α → V} {u : α → U}

theorem Cases.map {v : α → V} (hv : Cases X v) (f : V → U) : Cases X (fun b => f (v b)) :=
  match hv with
  | .fixed x => .fixed (f x)
  | @Cases.choose _ _ _ p dec x y hp hx hy => by
    have he (b) : f (if p b then x b else y b) = if p b then f (x b) else f (y b) :=
      apply_ite f _ _ _
    rw [funext he]
    exact .choose hp (hx.map f) (hy.map f)

theorem Cases.map₂ (hv : Cases X v) (hu : Cases X u) (f : V → U → T) :
    Cases X (fun b => f (v b) (u b)) := by
  induction hv with
  | fixed v => exact hu.map (f v)
  | @choose p dec x y h _ _ ih ik =>
    have he (b) : f (if p b then x b else y b) (u b) =
        if p b then f (x b) (u b) else f (y b) (u b) := by split <;> rfl
    rw [funext he]
    exact .choose h ih ik

theorem Cases.test {P : α → Prop} (hp : Cases X P) : Test X P := by
  induction hp with
  | fixed p => exact Test.const X p
  | @choose p dec x y h _ _ ih ik =>
    have hx : Calc X (fun b => flag (x b)) := ih
    have hy : Calc X (fun b => flag (y b)) := ik
    exact (h.ite hx hy).congr (by intro b; dsimp only; split <;> rfl)

theorem Cases.mem {l : α → List V} (hv : Cases X v) (hl : Cases X l) :
    Test X (fun b => v b ∈ l b) :=
  (hv.map₂ hl (fun x s => x ∈ s)).test

theorem Cases.S (hf : Calc X f) : Cases X (fun b => Body.S (f b)) :=
  .choose ((hf.mod (Calc.const X 2)).eq (Calc.const X 0)) (.fixed _) (.fixed _)

theorem Input.clockSig (ha : Input X a) (hr : Calc X f) (w : Clock) :
    Cases X (fun b => Body.clockSig (a b) (f b) w) := by
  have final := hr.eq ((Calc.const X 2).mul ha.slots)
  cases w with
  | guard | u | y | q1 | q2 | q3 | q4 | h1 | h2 => exact .fixed _
  | w t =>
    have hs := Cases.S ((hr.div (Calc.const X 2)).add (Calc.const X 1))
    exact hs.map (fun s => (C t,[Role.h,if t then f3 else f2] ++ s))
  | x t =>
    have hc : Cases X (fun b => if f b = 2*Body.slots (a b) then [d] else [Role.h]) :=
      .choose final (.fixed _) (.fixed _)
    exact hc.map (Prod.mk (C t))
  | e => exact .choose final (.fixed _) (.fixed _)

theorem Cases.itemRead (hk : Calc X f) (g : Role) :
    Cases X (fun b => Body.itemRead (f b) g) := by
  have hd : Cases X (fun b => Role.h :: Body.S (f b)) :=
    (Cases.S hk).map (List.cons Role.h)
  have parity := (hk.mod (Calc.const X 2)).eq (Calc.const X 1)
  have aux : Cases X (fun b => if f b % 2 = 1 then b2 else b3) :=
    .choose parity (.fixed _) (.fixed _)
  have hm := aux.map (fun z => if g = b1 ∨ g = z then [d] else [])
  exact .choose (Test.const X (g = c1 ∨ g = c2)) hd hm

theorem Input.sig (ha : Input X a) {v} (hv : KnownVertex X v) :
    Cases X (fun b => Body.sig (a b) (v b)) := by
  cases hv with
  | clk w hr => exact ha.clockSig hr w
  | itm g hj hk => exact (Cases.itemRead hk g).map (Prod.mk g)

theorem Input.signature (ha : Input X a) {x} (hx : KnownAtom X x) :
    Cases X (fun b => Reduction.signature (a b) (x b)) := by
  cases hx with
  | body hv => exact ha.sig hv
  | _ => exact .fixed _

theorem KnownAtom.layer {x} (hx : KnownAtom X x) : Calc X (fun b => Reduction.layer (x b)) := by
  cases hx <;> exact Calc.const _ _

end Lax334601Proofs.Machine
