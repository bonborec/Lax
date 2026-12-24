import Lax334601Proofs.Ram.Names
import Lax334601Proofs.Lift.Iterate

/-!
Known names of the simple lift: the constructor and copy are fixed, the inner name is known.
A scanned graph stays scanned under the simple lift.
-/

namespace Lax334601Proofs.Machine

set_option autoImplicit false

open Lax334601Proofs.CliqueWidth SimpleLiftVertex

variable {α β : Type} {X : Context α} {V : Type}

inductive KL (P : View V) {α : Type} (X : Context α) : (α → SimpleLiftVertex V) → Prop
  | apex : KL P X (fun _ => .apex)
  | core {v : α → V} (c : Fin 2) (h : P X v) : KL P X (fun b => .core c (v b))
  | guard {v : α → V} (c : Fin 2) (h : P X v) : KL P X (fun b => .guard c (v b))

/-- A view whose known names can be compared. -/
def Comparable (P : View V) : Prop :=
  ∀ {β : Type} {Y : Context β} {v w : β → V}, P Y v → P Y w → Test Y (fun b => v b = w b)

variable {P : View V} {l : α → List V} {E : α → V → V → Prop}

theorem KL.comparable (hc : Comparable P) : Comparable (KL P) := by
  intro β Y v w hv hw
  cases hv with
  | apex =>
    cases hw with
    | apex => exact (Test.const Y True).congr (fun _ => by simp)
    | core => exact (Test.const Y False).congr (fun _ => by simp)
    | guard => exact (Test.const Y False).congr (fun _ => by simp)
  | core c h =>
    cases hw with
    | apex => exact (Test.const Y False).congr (fun _ => by simp)
    | core d h' => exact ((Test.const Y (c = d)).and (hc h h')).congr (fun _ => by simp)
    | guard => exact (Test.const Y False).congr (fun _ => by simp)
  | guard c h =>
    cases hw with
    | apex => exact (Test.const Y False).congr (fun _ => by simp)
    | core => exact (Test.const Y False).congr (fun _ => by simp)
    | guard d h' => exact ((Test.const Y (c = d)).and (hc h h')).congr (fun _ => by simp)

theorem Graphs.liftView (G : Graphs X P l E) (hc : Comparable P) :
    Graphs X (KL P) (fun a => liftList (l a)) (fun a => liftRel (E a)) where
  scan := by
    have core (c : Fin 2) : Scan X (fun a => (l a).map (SimpleLiftVertex.core c)) (KL P) :=
      G.scan.map (fun _ v => SimpleLiftVertex.core c v) (by intro _ _ _ _ _ hv _; exact KL.core c hv)
    have guard (c : Fin 2) : Scan X (fun a => (l a).map (SimpleLiftVertex.guard c)) (KL P) :=
      G.scan.map (fun _ v => SimpleLiftVertex.guard c v) (by intro _ _ _ _ _ hv _; exact KL.guard c hv)
    have apex : Scan X (fun _ => [SimpleLiftVertex.apex]) (KL P) :=
      Scan.one (X := X) (P := KL P) (v := fun _ => .apex) (fun _ => .apex)
    exact (apex.append ((core 0).append ((guard 0).append ((core 1).append (guard 1))))).congr
      (fun _ => rfl)
  lift := by
    intro β γ Y Z σ e v hv
    cases hv with
    | apex => exact .apex
    | core c h => exact .core c (G.lift e h)
    | guard c h => exact .guard c (G.lift e h)
  rel := by
    intro β Y π e v w hv hw
    cases hv with
    | apex =>
      cases hw with
      | apex => exact Test.const Y False
      | core => exact Test.const Y True
      | guard => exact Test.const Y False
    | core c h =>
      cases hw with
      | apex => exact Test.const Y True
      | core d h' => exact (Test.const Y (c = d)).and (G.rel e h h')
      | guard d h' => exact (Test.const Y (c = d)).and (hc h h')
    | guard c h =>
      cases hw with
      | apex => exact Test.const Y False
      | core d h' => exact (Test.const Y (c = d)).and (hc h h')
      | guard => exact Test.const Y False

/-- The view of the names of the `d`-fold lift. -/
def KN (P : View V) : (d : ℕ) → View (LV d V)
  | 0 => P
  | d + 1 => KL (KN P d)

theorem KN.comparable (hc : Comparable P) : ∀ d, Comparable (KN P d)
  | 0 => hc
  | d + 1 => KL.comparable (KN.comparable hc d)

theorem Graphs.iter (G : Graphs X P l E) (hc : Comparable P) :
    ∀ d, Graphs X (KN P d) (fun a => liftNames d (l a)) (fun a => liftRels d (E a))
  | 0 => G
  | d + 1 => (G.iter hc d).liftView (KN.comparable hc d)

end Lax334601Proofs.Machine
