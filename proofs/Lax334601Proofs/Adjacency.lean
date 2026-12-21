import Lax334601Proofs.Values

namespace Lax334601Proofs.Machine
open Lax334601.ThreePartition Lax334601.CliqueWidth17Hard
variable {α β γ : Type} {X : Context α} {Y : Context β} {Z : Context γ}
  {a : α → Instance} {f g : α → ℕ} {π : β → α}
open Body Vertex Role Reduction Atom
attribute [local irreducible] Reduction.output

theorem Test.branch {p q r : α → Prop} [DecidablePred p]
    (hp : Test X p) (hq : Test X q) (hr : Test X r) :
    Test X (fun b => if p b then q b else r b) := by
  refine ((hp.and hq).or (hp.not.and hr)).congr ?_
  intro b
  by_cases hb : p b <;> simp [hb]

theorem Input.earlier (ha : Input X a) (hr : Calc X f) (hs : Calc X g) (v w : Clock) :
    Test X (fun b => Body.earlier (a b) (f b) v (g b) w) := by
  have read := ((ha.clockSig hr v).map Prod.fst).mem ((ha.clockSig hs w).map Prod.snd)
  have succ := hs.eq (hr.add (Calc.const X 1))
  have miss := succ.not.and read
  cases v <;> cases w <;> first | exact read | exact miss | exact succ

theorem Input.mixed (ha : Input X a) (hr : Calc X f) (v : Clock) (g : Role) :
    Test X (fun b => Body.mixed (a b) (f b) v g) := by
  have last := hr.eq ((Calc.const X 2).mul ha.slots)
  have read := Cases.mem (Cases.fixed (X := X) g) ((ha.clockSig hr v).map Prod.snd)
  exact (Test.const X (v = .u ∧ demand g)).or (last.and read)

theorem Input.edge (ha : Input X a) {v w} (hv : KnownVertex X v) (hw : KnownVertex X w) :
    Test X (fun b => Body.edge (a b) (v b) (w b)) := by
  cases hv with
  | clk v hr =>
    cases hw with
    | clk w hs =>
      exact (hr.eq hs).branch (Test.const X (v ≠ w))
        ((hr.lt hs).branch (ha.earlier hr hs v w) (ha.earlier hs hr w v))
    | itm g => exact ha.mixed hr v g
  | itm g hj hk =>
    cases hw with
    | clk v hr => exact ha.mixed hr v g
    | itm t hi hl =>
      have nbr := ((hk.add (Calc.const X 1)).eq hl).or ((hl.add (Calc.const X 1)).eq hk)
      exact (hj.eq hi).and (((hk.eq hl).and (Test.const X (g ≠ t))).or
        ((Test.const X (g = b1)).and ((Test.const X (t = b1)).and nbr)))

theorem Input.within (ha : Input X a) {v w} (hv : KnownAtom X v) (hw : KnownAtom X w) :
    Test X (fun b => Reduction.within (a b) (v b) (w b)) := by
  cases hv <;> cases hw <;> try exact Test.const X False
  exact ha.edge (by assumption) (by assumption)

theorem Input.across (ha : Input X a) {x y} (hx : KnownName X x) (hy : KnownName X y) :
    Test X (fun b => Reduction.across (a b) (x b) (y b)) := by
  have before := (hx.1.lt hy.1).or ((hx.1.eq hy.1).and (hx.2.layer.lt hy.2.layer))
  exact before.and (((ha.signature hx.2).map Prod.fst).mem ((ha.signature hy.2).map Prod.snd))

theorem Input.adjacent (ha : Input X a) {x y} (hx : KnownName X x) (hy : KnownName X y) :
    Test X (fun b => Reduction.adjacent (a b) (x b) (y b)) :=
  (ha.across hx hy).or ((ha.across hy hx).or
    ((hx.1.eq hy.1).and (ha.within hx.2 hy.2)))

end Lax334601Proofs.Machine
