import Lax334601Proofs.Ram.Lift
import Lax334601Proofs.Flat.Tree
import Lax334601Proofs.Connect

/-!
The RAM enumerates the names of the ordinary graph of its input and of every lift,
and writes the encoding of the numbered graph.
-/

namespace Lax334601Proofs.Machine

set_option autoImplicit false

open Lax334601Proofs.CW7 CW7.Flat CW7.Ordinary CW7.Numbers
open Lax334601Proofs.Indexing (Instance.a)

variable {α V U : Type} {X : Context α} {P : View V}

/-- A list that does not depend on the input, with computed fields. -/
theorem Scan.ofList (xs : List U) (f : α → U → V)
    (h : ∀ u ∈ xs, ∀ {β : Type} {Y : Context β} {π : β → α}, Extends Y X π →
      P Y (fun b => f (π b) u)) :
    Scan X (fun a => xs.map (f a)) P := by
  induction xs with
  | nil => exact (Scan.empty X P).congr (fun _ => rfl)
  | cons u xs ih =>
    exact ((Scan.one (v := fun a => f a u) (h u (by simp))).append
      (ih (fun u hu => h u (by simp [hu])))).congr (fun _ => rfl)

/-- Both components of a pair can be computed. -/
def Calc2 {α : Type} (X : Context α) (p : α → ℕ × ℕ) : Prop :=
  Calc X (fun x => (p x).1) ∧ Calc X (fun x => (p x).2)

theorem Calc2.mk {f g : α → ℕ} (hf : Calc X f) (hg : Calc X g) : Calc2 X (fun x => (f x, g x)) :=
  ⟨hf, hg⟩

theorem Calc2.lift {β : Type} {Y : Context β} {π : β → α} {p : α → ℕ × ℕ} (h : Calc2 X p)
    (e : Extends Y X π) : Calc2 Y (fun b => p (π b)) :=
  ⟨h.1.lift e, h.2.lift e⟩

theorem Calc2.ite {T : α → Prop} [DecidablePred T] {p q : α → ℕ × ℕ} (ht : Test X T)
    (hp : Calc2 X p) (hq : Calc2 X q) : Calc2 X (fun x => if T x then p x else q x) :=
  ⟨(ht.ite hp.1 hq.1).congr (fun _ => (apply_ite Prod.fst _ _ _).symm),
    (ht.ite hp.2 hq.2).congr (fun _ => (apply_ite Prod.snd _ _ _).symm)⟩

theorem Input.a {Q : α → Lax833301.ThreePartition.Instance} (h : Input X Q) {f : α → ℕ}
    (hf : Calc X f) : Calc X (fun x => Instance.a (Q x) (f x)) := by
  refine (h.field (hf.add (Calc.const X 2))).congr fun x => ?_
  simp only [fields, word]
  by_cases hl : f x < 3 * (Q x).m
  · simp [List.getElem?_eq_getElem (show f x < (List.range (3 * (Q x).m)).length by simpa using hl)]
  · rw [show f x + 2 = (f x) + 1 + 1 by omega]
    simp [Instance.a, hl]

/-! ## Body vertices -/

theorem scan_locals {p : α → ℕ × ℕ} {a b c : α → ℕ} (hp : Calc2 X p) (ha : Calc X a)
    (hb : Calc X b) (hc : Calc X c) :
    Scan X (fun x => locals (p x) (a x) (b x) (c x)) KFB :=
  Scan.ofList FKind.all (fun x k => FB.fnode (p x) (a x) (b x) (c x) k)
    (fun k _ _ _ _ e => KFB.fnode k (hp.1.lift e) (hp.2.lift e) (ha.lift e) (hb.lift e) (hc.lift e))

theorem scan_leafs {p : α → ℕ × ℕ} {q : α → ℕ} (hp : Calc2 X p) (hq : Calc X q) :
    Scan X (fun x => leafs (p x) (q x)) KFB :=
  Scan.ofList leafKinds (fun x k => FB.lnode (p x) (q x) k)
    (fun k _ _ _ _ e => KFB.lnode k (hp.1.lift e) (hp.2.lift e) (hq.lift e))

theorem calc_cpar {k c i : α → ℕ} {p : α → ℕ × ℕ} (hk : Calc X k) (hp : Calc2 X p)
    (hc : Calc X c) (hi : Calc X i) : Calc2 X (fun x => cpar (k x) (p x) (c x) (i x)) := by
  classical
  show Calc2 X (fun x => if i x = 0 then p x else (c x + i x - 1, c x + k x + 1))
  exact Calc2.ite (hi.eq (Calc.const X 0)) hp
    (Calc2.mk ((hc.add hi).sub (Calc.const X 1)) ((hc.add hk).add (Calc.const X 1)))

theorem scan_combB {k c : α → ℕ} {p : α → ℕ × ℕ} (hk : Calc X k) (hp : Calc2 X p)
    (hc : Calc X c) : Scan X (fun x => combB (k x) (p x) (c x)) KFB := by
  have steps : Scan X (fun x => (List.range (k x)).flatMap (combStep (k x) (p x) (c x))) KFB := by
    refine (Scan.range hk).flat (fun x i => combStep (k x) (p x) (c x) i) ?_
    intro β Y π e i hi _
    have hk' := hk.lift e
    have hc' := hc.lift e
    exact (scan_locals (calc_cpar hk' (hp.lift e) hc' hi) (hc'.add hi)
      ((hc'.add hi).add (Calc.const Y 1)) ((hc'.add hk').add (Calc.const Y 1))).append
      (scan_leafs (Calc2.mk (hc'.add hi) ((hc'.add hk').add (Calc.const Y 1))) (hc'.add hi))
  exact (steps.append (scan_leafs (calc_cpar hk hp hc hk) (hc.add hk))).congr fun _ => rfl

theorem scan_elemB {a e : α → ℕ} {p : α → ℕ × ℕ} (ha : Calc X a) (hp : Calc2 X p)
    (he : Calc X e) : Scan X (fun x => elemB (a x) (p x) (e x)) KFB := by
  have h2 := (Calc.const X 2).mul ha
  have k := ha.sub (Calc.const X 1)
  have q : Calc2 X (fun x => (e x, e x + 2 * a x)) := Calc2.mk he (he.add h2)
  exact ((scan_locals hp he (he.add ha) (he.add h2)).append
    ((scan_combB k q he).append (scan_combB k q (he.add ha)))).congr fun _ => rfl

theorem scan_triB {x y z e : α → ℕ} {p : α → ℕ × ℕ} (hx : Calc X x) (hy : Calc X y)
    (hz : Calc X z) (hp : Calc2 X p) (he : Calc X e) :
    Scan X (fun b => triB (x b) (y b) (z b) (p b) (e b)) KFB := by
  have two (f : α → ℕ) (hf : Calc X f) : Calc X (fun b => 2 * f b) := (Calc.const X 2).mul hf
  have T := he.add (two _ ((hx.add hy).add hz))
  have ex := he.add (two _ hx)
  have exy := ex.add (two _ hy)
  exact ((scan_locals hp he ex T).append
    ((scan_elemB hx (Calc2.mk he T) he).append
      ((scan_locals (Calc2.mk he T) ex exy T).append
        ((scan_elemB hy (Calc2.mk ex T) ex).append (scan_elemB hz (Calc2.mk ex T) exy))))).congr
    fun _ => rfl

/-! ## The instance tree -/

variable {Q : α → Lax833301.ThreePartition.Instance}

/-- Known triples of indices. -/
def KT : View (ℕ × ℕ × ℕ) := fun {_} X v =>
  Calc X (fun b => (v b).1) ∧ Calc X (fun b => (v b).2.1) ∧ Calc X (fun b => (v b).2.2)

theorem Input.triples (h : Input X Q) : Scan X (fun x => ntriples (Q x)) KT := by
  classical
  have hm : Calc X (fun x => 3 * (Q x).m) := (Calc.const X 3).mul h.m
  refine (Scan.range hm).flat _ ?_
  intro β Y π e i hi _
  refine (Scan.range (hm.lift e)).flat _ ?_
  intro γ Z σ e' j hj _
  refine (Scan.range ((hm.lift e).lift e')).flat _ ?_
  intro δ W τ e'' k hk _
  have hQ := ((h.lift e).lift e').lift e''
  have hi' := (hi.lift e').lift e''
  have hj' := hj.lift e''
  have test := (((hQ.a hi').add (hQ.a hj')).add (hQ.a hk)).eq hQ.b
  refine Scan.ite test ?_ (Scan.empty W KT)
  refine Scan.one (v := fun d => (i (σ (τ d)), j (τ d), k d)) ?_
  intro ε E ρ f
  exact ⟨hi'.lift f, hj'.lift f, hk.lift f⟩

theorem Input.count (h : Input X Q) : Calc X (fun x => Numbers.count (Q x)) :=
  h.triples.length.congr fun _ => count_eq.symm

theorem Input.tripleAt (h : Input X Q) {j : α → ℕ} (hj : Calc X j)
    (lt : ∀ x, j x < Numbers.count (Q x)) :
    Calc X (fun x => Instance.a (Q x) (tripleAt (Q x) (j x)).1) ∧
    Calc X (fun x => Instance.a (Q x) (tripleAt (Q x) (j x)).2.1) ∧
    Calc X (fun x => Instance.a (Q x) (tripleAt (Q x) (j x)).2.2) := by
  have lt' : ∀ x, j x < (ntriples (Q x)).length := fun x => count_eq ▸ lt x
  refine ⟨h.a (h.triples.pick (fun p => p.1) (0, 0, 0) hj lt' ?_),
    h.a (h.triples.pick (fun p => p.2.1) (0, 0, 0) hj lt' ?_),
    h.a (h.triples.pick (fun p => p.2.2) (0, 0, 0) hj lt' ?_)⟩
  · intro β Y π e v hv; exact hv.1
  · intro β Y π e v hv; exact hv.2.1
  · intro β Y π e v hv; exact hv.2.2

theorem Input.bodies (h : Input X Q) :
    Scan X (fun x => bodies (tree (Q x)) (0, 0) 0) KFB := by
  classical
  have hn := h.count
  have hB : Calc X (fun x => 2 * (Q x).b) := (Calc.const X 2).mul h.b
  have steps : Scan X (fun x => (List.range (Numbers.count (Q x))).flatMap (treeStep (Q x))) KFB := by
    refine (Scan.range hn).flat (fun x j => treeStep (Q x) j) ?_
    intro β Y π e j hj mem
    have hQ := h.lift e
    have hn' := hn.lift e
    have hB' := hB.lift e
    have lt : ∀ b, j b < Numbers.count (Q (π b)) := fun b => List.mem_range.mp (mem b)
    obtain ⟨hx, hy, hz⟩ := hQ.tripleAt hj lt
    have off := hB'.mul hj
    have total := hB'.mul hn'
    have spar : Calc2 Y (fun b => sparQ (Q (π b)) (j b)) := by
      show Calc2 Y (fun b => if j b = 0 then (0, 0) else
        (2 * (Q (π b)).b * (j b - 1), 2 * (Q (π b)).b * Numbers.count (Q (π b))))
      exact Calc2.ite (hj.eq (Calc.const Y 0)) (Calc2.mk (Calc.const Y 0) (Calc.const Y 0))
        (Calc2.mk (hB'.mul (hj.sub (Calc.const Y 1))) total)
    have tpar : Calc2 Y (fun b => tparQ (Q (π b)) (j b)) := by
      show Calc2 Y (fun b => if j b + 1 < Numbers.count (Q (π b)) then
        (2 * (Q (π b)).b * j b, 2 * (Q (π b)).b * Numbers.count (Q (π b))) else sparQ (Q (π b)) (j b))
      exact Calc2.ite ((hj.add (Calc.const Y 1)).lt hn') (Calc2.mk off total) spar
    have node := Scan.ite ((hj.add (Calc.const Y 1)).lt hn')
      (scan_locals spar off (hB'.mul (hj.add (Calc.const Y 1))) total) (Scan.empty Y KFB)
    exact (node.append (scan_triB hx hy hz tpar off)).congr fun _ => rfl
  have leaf := scan_leafs (X := X) (p := fun _ => (0, 0)) (q := fun _ => 0)
    (Calc2.mk (Calc.const X 0) (Calc.const X 0)) (Calc.const X 0)
  exact (Scan.ite (hn.eq (Calc.const X 0)) leaf steps).congr fun x => by
    rw [bodies_tree, treeB]

/-! ## Walls and jobs -/

inductive KFW {α : Type} (X : Context α) : (α → FW) → Prop
  | mk {q : α → ℕ} (bit : Bool) (hq : Calc X q) : KFW X (fun b => ⟨q b, bit⟩)

theorem KFW.vertex {w : α → FW} (h : KFW X w) : KFV X (fun b => .wall (w b)) := by
  cases h with
  | mk bit hq => exact .wall bit hq

theorem Input.walls (h : Input X Q) : Scan X (fun x => walls (tree (Q x)) 0) KFW := by
  classical
  have cap : Calc X (fun x => (tree (Q x)).cap) :=
    (Test.ite (h.count.eq (Calc.const X 0)) (Calc.const X 1)
      (((Calc.const X 2).mul h.b).mul h.count)).congr fun x => tree_cap.symm
  refine ((Scan.range cap).flat (fun _ q => [(⟨0 + q, false⟩ : FW), ⟨0 + q, true⟩]) ?_).congr
    fun x => (walls_eq _ _).symm
  intro β Y π e q hq _
  exact Scan.ofList [false, true] (fun b bit => (⟨0 + q b, bit⟩ : FW))
    (fun bit _ _ _ _ e' => .mk bit ((Calc.const Y 0).add hq |>.lift e'))

theorem Input.jobs (h : Input X Q) : Scan X (fun x => jobs (Q x)) KFJ := by
  classical
  have hm : Calc X (fun x => 3 * (Q x).m) := (Calc.const X 3).mul h.m
  have items : Calc X (fun x => itemCount (Q x)) :=
    hm.add (h.count.sub h.m)
  refine (Scan.range items).flat _ ?_
  intro β Y π e i hi _
  have hQ := h.lift e
  have size : Calc Y (fun b => itemSize (Q (π b)) (i b)) :=
    (Test.ite (hi.lt (hm.lift e)) ((Calc.const Y 2).mul (hQ.a hi))
      ((Calc.const Y 2).mul hQ.b)).congr fun b => (itemSize_eq _).symm
  have arms : Scan Y (fun b => (List.range (itemSize (Q (π b)) (i b))).flatMap
      fun p => [FJ.arm (i b) p .red, .arm (i b) p .blue, .arm (i b) p .center]) KFJ := by
    refine (Scan.range size).flat _ ?_
    intro γ Z σ e' p hp _
    exact Scan.ofList [Shade.red, .blue, .center] (fun c s => FJ.arm (i (σ c)) (p c) s)
      (fun s _ _ _ _ e'' => .arm s ((hi.lift e').lift e'') (hp.lift e''))
  have hub : Scan Y (fun b => [FJ.hub (i b)]) KFJ :=
    Scan.one (v := fun b => FJ.hub (i b)) fun e' => .hub (hi.lift e')
  exact arms.append hub

/-! ## Vertices, locations and names -/

theorem Input.verts (h : Input X Q) : Scan X (fun x => vertsQ (Q x)) KFV := by
  have b : Scan X (fun x => (Flat.bodies (tree (Q x)) (0, 0) 0).map FV.body) KFV :=
    h.bodies.map (fun _ v => FV.body v) (by intro _ _ _ _ _ hv _; exact .body hv)
  have w : Scan X (fun x => (Flat.walls (tree (Q x)) 0).map FV.wall) KFV :=
    h.walls.map (fun _ v => FV.wall v) (by intro _ _ _ _ _ hv _; exact hv.vertex)
  have j : Scan X (fun x => (Flat.jobs (Q x)).map FV.job) KFV :=
    h.jobs.map (fun _ v => FV.job v) (by intro _ _ _ _ _ hv _; exact .job hv)
  exact (b.append (w.append j)).congr fun _ => rfl

theorem fixed_isHv {l : FLoc} (hl : l ∈ fixedLocs) : l.isHv = false := by
  simp only [fixedLocs, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem Input.locs (h : Input X Q) : Scan X (fun x => locList (vertsQ (Q x))) KFLoc := by
  have v : Scan X (fun x => (vertsQ (Q x)).map FLoc.hv) KFLoc :=
    h.verts.map (fun _ v => FLoc.hv v) (by intro _ _ _ _ _ hv _; exact .hv hv)
  have f : Scan X (fun _ => fixedLocs) KFLoc :=
    (Scan.ofList fixedLocs (fun _ l => l) (fun l hl _ _ _ _ => .fixed l (fixed_isHv hl))).congr
      fun _ => List.map_id' _
  have p : Scan X (fun _ => (List.finRange 7).map FLoc.probe) KFLoc :=
    Scan.ofList (List.finRange 7) (fun _ i => FLoc.probe i) (fun i _ _ _ _ _ => .fixed _ rfl)
  exact (v.append (f.append p)).congr fun _ => rfl

theorem Input.base (h : Input X Q) : Scan X (fun x => baseQ (Q x)) KBase := by
  refine ((Scan.range (Calc.const X 228)).flat (fun x i => (locList (vertsQ (Q x))).map (i, ·))
    ?_).congr fun _ => rfl
  intro β Y π e i hi _
  exact (h.locs.lift e).map (fun b l => (i b, l))
    (by intro _ _ _ e' _ hl _; exact ⟨hi.lift e', hl⟩)

theorem KBase.stable {β γ : Type} {Y : Context β} {Z : Context γ} {σ : γ → β}
    (e : Extends Z Y σ) {v : β → Base} (hv : KBase Y v) : KBase Z (fun c => v (σ c)) :=
  hv.lift e

theorem Input.graphs (h : Input X Q) :
    Graphs X KBase (fun x => baseQ (Q x)) (fun _ => badj) where
  scan := h.base
  lift := KBase.stable
  rel _ _ _ hv hw := KBase.adj hv hw

/-- The encoding of the numbered `d`-fold lift can be written. -/
theorem Input.write (h : Input X Q) (d : ℕ) :
    Print X (fun x => Machine.encode (CSR.encode (Connect.names (Q x) d) (Connect.rels d))) :=
  (h.graphs.iter (fun hv hw => KBase.eq hv hw) d).write

end Lax334601Proofs.Machine
