import Lax334601Proofs.Ram.Tools
import Lax334601Proofs.Flat.Graph

/-!
Known flat names: the constructors and finite parts are fixed, the numbers are computed.
Equality and the adjacency of known names can be tested.
-/

namespace Lax334601Proofs.Machine

set_option autoImplicit false

open Lax334601Proofs.CW7 CW7.Flat CW7.Ordinary

variable {α β : Type} {X : Context α} {Y : Context β} {π : β → α}

inductive KFB {α : Type} (X : Context α) : (α → FB) → Prop
  | fnode {p : α → ℕ × ℕ} {a b c : α → ℕ} (k : FKind) (h1 : Calc X (fun x => (p x).1))
      (h2 : Calc X (fun x => (p x).2)) (ha : Calc X a) (hb : Calc X b) (hc : Calc X c) :
      KFB X (fun x => .fnode (p x) (a x) (b x) (c x) k)
  | lnode {p : α → ℕ × ℕ} {q : α → ℕ} (k : Leaf.Node) (h1 : Calc X (fun x => (p x).1))
      (h2 : Calc X (fun x => (p x).2)) (hq : Calc X q) :
      KFB X (fun x => .lnode (p x) (q x) k)

inductive KFJ {α : Type} (X : Context α) : (α → FJ) → Prop
  | arm {i p : α → ℕ} (c : Shade) (hi : Calc X i) (hp : Calc X p) :
      KFJ X (fun x => .arm (i x) (p x) c)
  | hub {i : α → ℕ} (hi : Calc X i) : KFJ X (fun x => .hub (i x))

inductive KFV {α : Type} (X : Context α) : (α → FV) → Prop
  | body {x : α → FB} (h : KFB X x) : KFV X (fun b => .body (x b))
  | wall {q : α → ℕ} (bit : Bool) (hq : Calc X q) : KFV X (fun b => .wall ⟨q b, bit⟩)
  | job {v : α → FJ} (h : KFJ X v) : KFV X (fun b => .job (v b))

def _root_.Lax334601Proofs.CW7.Flat.FLoc.isHv : FLoc → Bool
  | .hv _ => true
  | _ => false

theorem hv_ne_fixed (x : FV) (l : FLoc) (hl : l.isHv = false) : FLoc.hv x ≠ l := by
  rintro rfl; cases hl

theorem inside_body_fixed (x : FB) (l : FLoc) (hl : l.isHv = false) :
    ¬ FLoc.inside (.hv (.body x)) l := by
  cases l <;> simp_all [FLoc.isHv, FLoc.inside]

theorem inside_job_fixed (x : FJ) (l : FLoc) (hl : l.isHv = false) :
    ¬ FLoc.inside (.hv (.job x)) l := by
  cases l <;> simp_all [FLoc.isHv, FLoc.inside]

theorem inside_wall_fixed (x : FW) (l : FLoc) (hl : l.isHv = false) :
    FLoc.inside (.hv (.wall x)) l ↔ l.ticks = true := by
  cases l <;> simp_all [FLoc.isHv, FLoc.inside]

theorem inside_fixed_body (x : FB) (l : FLoc) (hl : l.isHv = false) :
    ¬ FLoc.inside l (.hv (.body x)) := by
  cases l <;> simp_all [FLoc.isHv, FLoc.inside]

theorem inside_fixed_job (x : FJ) (l : FLoc) (hl : l.isHv = false) :
    ¬ FLoc.inside l (.hv (.job x)) := by
  cases l <;> simp_all [FLoc.isHv, FLoc.inside]

theorem inside_fixed_wall (x : FW) (l : FLoc) (hl : l.isHv = false) :
    FLoc.inside l (.hv (.wall x)) ↔ l.ticks = true := by
  cases l <;> simp_all [FLoc.isHv, FLoc.inside]

inductive KFLoc {α : Type} (X : Context α) : (α → FLoc) → Prop
  | hv {x : α → FV} (h : KFV X x) : KFLoc X (fun b => .hv (x b))
  | fixed (l : FLoc) (h : l.isHv = false) : KFLoc X (fun _ => l)

/-- Known flat names of the ordinary graph. -/
def KBase : View Base := fun {_} X v => Calc X (fun b => (v b).1) ∧ KFLoc X (fun b => (v b).2)

/-! ## Extensions -/

theorem KFB.lift {x : α → FB} (h : KFB X x) (e : Extends Y X π) : KFB Y (fun b => x (π b)) := by
  cases h with
  | fnode k h1 h2 ha hb hc => exact .fnode k (h1.lift e) (h2.lift e) (ha.lift e) (hb.lift e) (hc.lift e)
  | lnode k h1 h2 hq => exact .lnode k (h1.lift e) (h2.lift e) (hq.lift e)

theorem KFJ.lift {x : α → FJ} (h : KFJ X x) (e : Extends Y X π) : KFJ Y (fun b => x (π b)) := by
  cases h with
  | arm c hi hp => exact .arm c (hi.lift e) (hp.lift e)
  | hub hi => exact .hub (hi.lift e)

theorem KFV.lift {x : α → FV} (h : KFV X x) (e : Extends Y X π) : KFV Y (fun b => x (π b)) := by
  cases h with
  | body h => exact .body (h.lift e)
  | wall bit hq => exact .wall bit (hq.lift e)
  | job h => exact .job (h.lift e)

theorem KFLoc.lift {x : α → FLoc} (h : KFLoc X x) (e : Extends Y X π) :
    KFLoc Y (fun b => x (π b)) := by
  cases h with
  | hv h => exact .hv (h.lift e)
  | fixed l h => exact .fixed l h

theorem KBase.lift {x : α → Base} (h : KBase X x) (e : Extends Y X π) :
    KBase Y (fun b => x (π b)) :=
  ⟨h.1.lift e, h.2.lift e⟩

/-! ## Body vertices -/

theorem KFB.hue {x : α → FB} (h : KFB X x) : ∃ c, ∀ b, (x b).hue = c := by
  cases h with
  | fnode k => exact ⟨k.hue, fun _ => rfl⟩
  | lnode k => exact ⟨Leaf.hue k, fun _ => rfl⟩

theorem KFB.laux {x : α → FB} (h : KFB X x) : ∃ c, ∀ b, (x b).laux = c := by
  cases h with
  | fnode k => exact ⟨k.aux, fun _ => rfl⟩
  | lnode k => exact ⟨Leaf.aux k, fun _ => rfl⟩

theorem KFB.par {x : α → FB} (h : KFB X x) :
    Calc X (fun b => (x b).par.1) ∧ Calc X (fun b => (x b).par.2) := by
  cases h with
  | fnode k h1 h2 => exact ⟨h1, h2⟩
  | lnode k h1 h2 => exact ⟨h1, h2⟩

theorem KFB.lo {x : α → FB} (h : KFB X x) : Calc X (fun b => (x b).lo) := by
  cases h with
  | fnode k h1 h2 ha => exact ha
  | lnode k h1 h2 hq => exact hq

theorem KFB.hi {x : α → FB} (h : KFB X x) : Calc X (fun b => (x b).hi) := by
  cases h with
  | fnode k h1 h2 ha hb hc => exact hc
  | lnode k h1 h2 hq => exact hq.add (Calc.const X 1)

theorem KFB.aux {x : α → FB} (h : KFB X x) : Test X (fun b => (x b).aux = true) := by
  obtain ⟨c, hc⟩ := h.laux
  refine (h.par.2.eq (Calc.const X 0)).and (Test.const X (c = true)) |>.congr ?_
  intro b
  simp [FB.aux, hc]

theorem KFB.eq {x y : α → FB} (hx : KFB X x) (hy : KFB X y) : Test X (fun b => x b = y b) := by
  cases hx with
  | fnode k h1 h2 ha hb hc =>
    cases hy with
    | fnode k' h1' h2' ha' hb' hc' =>
      refine ((h1.eq h1').and ((h2.eq h2').and ((ha.eq ha').and ((hb.eq hb').and
        ((hc.eq hc').and (Test.const X (k = k'))))))).congr ?_
      intro b
      simp only [FB.fnode.injEq, Prod.ext_iff]
      tauto
    | lnode => exact (Test.const X False).congr (fun _ => by simp)
  | lnode k h1 h2 hq =>
    cases hy with
    | fnode => exact (Test.const X False).congr (fun _ => by simp)
    | lnode k' h1' h2' hq' =>
      refine ((h1.eq h1').and ((h2.eq h2').and ((hq.eq hq').and
        (Test.const X (k = k'))))).congr ?_
      intro b
      simp only [FB.lnode.injEq, Prod.ext_iff]
      tauto

theorem KFB.edge {x y : α → FB} (hx : KFB X x) (hy : KFB X y) :
    Test X (fun b => (x b).edge (y b)) := by
  cases hx with
  | fnode k h1 h2 ha hb hc =>
    cases hy with
    | fnode k' h1' h2' ha' hb' hc' =>
      refine ((h1.eq h1').and ((h2.eq h2').and ((ha.eq ha').and ((hb.eq hb').and
        ((hc.eq hc').and (Test.const X (k.edge k'))))))).congr ?_
      intro b
      simp only [FB.edge, Prod.ext_iff]
      tauto
    | lnode => exact Test.const X False
  | lnode k h1 h2 hq =>
    cases hy with
    | fnode => exact Test.const X False
    | lnode k' h1' h2' hq' =>
      refine ((h1.eq h1').and ((h2.eq h2').and ((hq.eq hq').and
        (Test.const X (Leaf.edge k k'))))).congr ?_
      intro b
      simp only [FB.edge, Prod.ext_iff]
      tauto

theorem KFB.sees {x : α → FB} (hx : KFB X x) {q : α → ℕ} (hq : Calc X q) (bit : Bool) :
    Test X (fun b => (x b).sees ⟨q b, bit⟩) := by
  classical
  have inside := (hx.lo.le hq).and (hq.lt hx.hi)
  obtain ⟨c, hc⟩ := hx.laux
  have outside : Test X (fun b => inPar (x b).par (q b) → (x b).laux = false) :=
    (((hx.par.1.le hq).and (hq.lt hx.par.2)).imp (Test.const X (c = false))).congr
      (fun b => by simp only [inPar, hc])
  have local_ : Test X (fun b => match x b with
      | .fnode _ _ m _ k => k.sees (decide (m ≤ q b))
      | .lnode _ _ k => Leaf.sees k bit) := by
    cases hx with
    | fnode k h1 h2 ha hb hc => exact Test.bool hb hq k.sees
    | lnode k => exact Test.const X (Leaf.sees k bit)
  refine (Test.branch inside local_ outside).congr ?_
  intro b
  simp only [FB.sees, inPar]
  split_ifs <;> exact Iff.rfl

/-! ## Jobs and vertices -/

theorem KFJ.col {x : α → FJ} (h : KFJ X x) : ∃ c, ∀ b, (x b).col = c := by
  cases h with
  | arm c => exact ⟨c.col, fun _ => rfl⟩
  | hub => exact ⟨some false, fun _ => rfl⟩

theorem KFJ.eq {x y : α → FJ} (hx : KFJ X x) (hy : KFJ X y) : Test X (fun b => x b = y b) := by
  cases hx with
  | arm c hi hp =>
    cases hy with
    | arm d hi' hp' =>
      refine ((hi.eq hi').and ((hp.eq hp').and (Test.const X (c = d)))).congr ?_
      intro b; simp only [FJ.arm.injEq]
    | hub => exact (Test.const X False).congr (fun _ => by simp)
  | hub hi =>
    cases hy with
    | arm => exact (Test.const X False).congr (fun _ => by simp)
    | hub hi' => exact (hi.eq hi').congr (fun _ => by simp)

theorem KFJ.edge {x y : α → FJ} (hx : KFJ X x) (hy : KFJ X y) :
    Test X (fun b => (x b).edge (y b)) := by
  cases hx with
  | arm c hi hp =>
    cases hy with
    | arm d hi' hp' => exact (hi.eq hi').and ((hp.eq hp').and (Test.const X (c.touch d)))
    | hub hi' => exact (hi'.eq hi).and (Test.const X (c = .center))
  | hub hi =>
    cases hy with
    | arm d hi' => exact (hi.eq hi').and (Test.const X (d = .center))
    | hub => exact Test.const X False

theorem KFV.eq {x y : α → FV} (hx : KFV X x) (hy : KFV X y) : Test X (fun b => x b = y b) := by
  cases hx with
  | body h =>
    cases hy with
    | body h' => exact (h.eq h').congr (fun _ => by simp)
    | wall => exact (Test.const X False).congr (fun _ => by simp)
    | job => exact (Test.const X False).congr (fun _ => by simp)
  | wall bit hq =>
    cases hy with
    | body => exact (Test.const X False).congr (fun _ => by simp)
    | wall bit' hq' =>
      refine ((hq.eq hq').and (Test.const X (bit = bit'))).congr ?_
      intro b; simp [FW.mk.injEq]
    | job => exact (Test.const X False).congr (fun _ => by simp)
  | job h =>
    cases hy with
    | body => exact (Test.const X False).congr (fun _ => by simp)
    | wall => exact (Test.const X False).congr (fun _ => by simp)
    | job h' => exact (h.eq h').congr (fun _ => by simp)

theorem KFV.output {x : α → FV} (h : KFV X x) (k : Color) : Test X (fun b => (x b).output = k) := by
  classical
  cases h with
  | body h =>
    obtain ⟨c, hc⟩ := h.hue
    refine (Test.branch h.aux (Test.const X (Vertex.auxPaint c = k))
      (Test.const X (Vertex.paint c = k))).congr ?_
    intro b
    simp only [FV.output, hc]
    split_ifs <;> simp_all
  | wall => exact Test.const X ((4 : Color) = k)
  | job h =>
    obtain ⟨c, hc⟩ := h.col
    exact (Test.const X (c.elim 5 Vertex.paint = k)).congr (fun b => by simp only [FV.output, hc])

theorem KFV.adj {x y : α → FV} (hx : KFV X x) (hy : KFV X y) : Test X (fun b => (x b).adj (y b)) := by
  cases hx with
  | body h =>
    cases hy with
    | body h' => exact h.edge h'
    | wall bit hq => exact h.sees hq bit
    | job => exact Test.const X False
  | wall bit hq =>
    cases hy with
    | body h' => exact h'.sees hq bit
    | wall bit' hq' =>
      refine ((hq.eq hq').and (Test.const X (bit = bit'))).not.congr ?_
      intro b; simp [FV.adj, FW.mk.injEq]
    | job h' =>
      obtain ⟨c, hc⟩ := h'.col
      exact (Test.const X (c ≠ none)).congr (fun b => by simp only [FV.adj, hc])
  | job h =>
    cases hy with
    | body => exact Test.const X False
    | wall =>
      obtain ⟨c, hc⟩ := h.col
      exact (Test.const X (c ≠ none)).congr (fun b => by simp only [FV.adj, hc])
    | job h' => exact h.edge h'

/-! ## Locations -/

def colors : List Color := List.finRange 6
def roles : List Role := [.one, .two, .three, .four]

theorem mem_colors (c : Color) : c ∈ colors := List.mem_finRange c
theorem mem_roles (r : Role) : r ∈ roles := by cases r <;> simp [roles]

theorem KFLoc.role {v : α → FLoc} (h : KFLoc X v) (r : Role) : Test X (fun b => (v b).role = r) := by
  cases h with
  | @hv x h =>
    exact Test.cases colors (fun b => (x b).output) (fun _ k => roleOf k = r)
      (fun b => mem_colors _) (fun k _ => h.output k) (fun k _ => Test.const X _)
  | fixed l => exact Test.const X _

theorem KFLoc.reads {v : α → FLoc} (h : KFLoc X v) (r : Role) :
    Test X (fun b => (v b).reads r = true) := by
  cases h with
  | @hv x h =>
    exact Test.cases colors (fun b => (x b).output) (fun _ k => readsOf k r = true)
      (fun b => mem_colors _) (fun k _ => h.output k) (fun k _ => Test.const X _)
  | fixed l => exact Test.const X _

theorem KFLoc.front {v : α → FLoc} (h : KFLoc X v) : Test X (fun b => (v b).front = true) := by
  cases h with
  | hv h => exact (Test.const X False).congr (fun _ => by simp [FLoc.front])
  | fixed l => exact Test.const X _

theorem KFLoc.clock {v : α → FLoc} (h : KFLoc X v) : Test X (fun b => (v b).clock = true) := by
  cases h with
  | hv h =>
    cases h with
    | body => exact (Test.const X False).congr (fun _ => by simp [FLoc.clock])
    | wall => exact (Test.const X True).congr (fun _ => by simp [FLoc.clock])
    | job => exact (Test.const X False).congr (fun _ => by simp [FLoc.clock])
  | fixed l => exact Test.const X _

theorem KFLoc.eq {v w : α → FLoc} (hv : KFLoc X v) (hw : KFLoc X w) :
    Test X (fun b => v b = w b) := by
  cases hv with
  | hv h =>
    cases hw with
    | hv h' => exact (h.eq h').congr (fun _ => by simp)
    | fixed l hl =>
      exact (Test.const X False).congr fun b => iff_of_false id (hv_ne_fixed _ l hl)
  | fixed l hl =>
    cases hw with
    | hv h' =>
      exact (Test.const X False).congr fun b => iff_of_false id (hv_ne_fixed _ l hl).symm
    | fixed l' => exact Test.const X _

theorem KFLoc.inside {v w : α → FLoc} (hv : KFLoc X v) (hw : KFLoc X w) :
    Test X (fun b => FLoc.inside (v b) (w b)) := by
  cases hv with
  | hv h =>
    cases hw with
    | hv h' => exact h.adj h'
    | fixed l hl =>
      cases h with
      | body =>
        exact (Test.const X False).congr fun b => iff_of_false id (inside_body_fixed _ l hl)
      | wall =>
        exact (Test.const X (FLoc.ticks l = true)).congr fun b => (inside_wall_fixed _ l hl).symm
      | job =>
        exact (Test.const X False).congr fun b => iff_of_false id (inside_job_fixed _ l hl)
  | fixed l hl =>
    cases hw with
    | hv h' =>
      cases h' with
      | body =>
        exact (Test.const X False).congr fun b => iff_of_false id (inside_fixed_body _ l hl)
      | wall =>
        exact (Test.const X (FLoc.ticks l = true)).congr fun b => (inside_fixed_wall _ l hl).symm
      | job =>
        exact (Test.const X False).congr fun b => iff_of_false id (inside_fixed_job _ l hl)
    | fixed l' => exact Test.const X _

/-! ## Flat names -/

theorem flater_test {i j : α → ℕ} {v w : α → FLoc} (hi : Calc X i) (hj : Calc X j)
    (hv : KFLoc X v) (hw : KFLoc X w) :
    Test X (fun b => flater (i b) (v b) (j b) (w b)) := by
  have reads := Test.cases roles (fun b => (v b).role) (fun b r => (w b).reads r = true)
    (fun b => mem_roles _) (fun r _ => hv.role r) (fun r _ => hw.reads r)
  exact reads.and ((hj.eq (hi.add (Calc.const X 1))).and (hv.front.and hw.clock)).not

theorem KBase.eq {x y : α → Base} (hx : KBase X x) (hy : KBase X y) :
    Test X (fun b => x b = y b) :=
  ((hx.1.eq hy.1).and (hx.2.eq hy.2)).congr fun _ => Prod.ext_iff.symm

theorem KBase.adj {x y : α → Base} (hx : KBase X x) (hy : KBase X y) :
    Test X (fun b => badj (x b) (y b)) := by
  classical
  refine (Test.branch (hx.1.eq hy.1) (hx.2.inside hy.2)
    (Test.branch (hx.1.lt hy.1) (flater_test hx.1 hy.1 hx.2 hy.2)
      (flater_test hy.1 hx.1 hy.2 hx.2))).congr ?_
  intro _
  rfl

end Lax334601Proofs.Machine
