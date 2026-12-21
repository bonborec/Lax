import Lax334601Proofs.Input
import Lax334601Proofs.Scan
import Lax334601Proofs.Reduction

namespace Lax334601Proofs.Machine
open Lax334601.ThreePartition Lax334601.CliqueWidth17Hard
variable {α β γ : Type} {X : Context α} {Y : Context β} {Z : Context γ}
  {a : α → Instance} {f g : α → ℕ} {π : β → α}
open Body Vertex Role Reduction Atom
attribute [local irreducible] Reduction.output

/-- Constructor and role choices come from fixed finite lists. Only the
numerical indices of a vertex need to be calculated at run time. -/
inductive KnownVertex (X : Context α) : (α → Vertex) → Prop
  | clk {r : α → ℕ} (v : Clock) (hr : Calc X r) : KnownVertex X (fun b => clock (r b) v)
  | itm {j k : α → ℕ} (g : Role) (hj : Calc X j) (hk : Calc X k) :
      KnownVertex X (fun b => item (j b) (k b) g)

inductive KnownAtom (X : Context α) : (α → Atom) → Prop
  | dummy (g : Role) : KnownAtom X (fun _ => .dummy g)
  | body {v : α → Vertex} (h : KnownVertex X v) : KnownAtom X (fun b => .body (v b))
  | probe (t : List Role) : KnownAtom X (fun _ => .probe t)
  | universal : KnownAtom X (fun _ => .universal)

def KnownName (X : Context α) (x : α → Name) :=
  Calc X (fun b => (x b).1) ∧ KnownAtom X (fun b => (x b).2)

theorem KnownVertex.lift {v} (h : KnownVertex X v) (e : Extends Y X π) :
    KnownVertex Y (fun b => v (π b)) := by
  cases h with
  | clk v hr => exact .clk v (hr.lift e)
  | itm g hj hk => exact .itm g (hj.lift e) (hk.lift e)

theorem KnownAtom.lift {v} (h : KnownAtom X v) (e : Extends Y X π) :
    KnownAtom Y (fun b => v (π b)) := by
  cases h with
  | dummy g => exact .dummy g
  | body h => exact .body (h.lift e)
  | probe t => exact .probe t
  | universal => exact .universal

theorem KnownName.lift {v} (h : KnownName X v) (e : Extends Y X π) :
    KnownName Y (fun b => v (π b)) := ⟨h.1.lift e,h.2.lift e⟩

theorem Input.slots (h : Input X a) : Calc X (fun b => Body.slots (a b)) :=
  (Calc.const X 14).mul (h.m.mul h.b)

theorem Input.clock (h : Input X a) (hr : Calc X f) :
    Scan X (fun b => clockGroup (a b) (f b)) Fixed := by
  let i b := f b / 2
  have two := Calc.const X 2
  have hi : Calc X i := hr.div two
  have odd := (hr.mod two).eq (Calc.const X 1)
  have first := hi.eq (Calc.const X 0)
  have last := hi.eq h.slots
  have boundary := first.not.and (((Calc.const X 14).mul h.b).dvd hi)
  unfold clockGroup
  dsimp only
  apply Scan.append (Scan.const X _)
  apply Scan.ite odd (Scan.const X _)
  apply Scan.append
  · exact Scan.ite first (Scan.const X _) (Scan.const X _)
  · apply Scan.ite last (Scan.const X _)
    apply Scan.append (Scan.const X _)
    exact Scan.ite boundary (Scan.const X _) (Scan.const X _)

theorem Input.clockVertices (h : Input X a) :
    Scan X (fun b => (List.range (2*Body.slots (a b)+1)).flatMap fun r =>
      (clockGroup (a b) r).map (Vertex.clock r)) KnownVertex := by
  have n := ((Calc.const X 2).mul h.slots).add (Calc.const X 1)
  apply (Scan.range n).flat (fun b r => (clockGroup (a b) r).map (Vertex.clock r))
  intro β Y π e r hr _
  apply ((h.lift e).clock hr).map (fun c v => Vertex.clock (r c) v)
  intro γ Z σ d v hv _
  obtain ⟨v₀,hv⟩ := hv
  rw [funext hv]
  exact .clk _ (Calc.lift hr d)

theorem Input.itemVertices (h : Input X a) :
    Scan X (fun b => (List.range (3*(a b).m)).flatMap fun j =>
      (List.range (14*(a b).a j)).flatMap fun k =>
        itemRoles.map (Vertex.item j (k+1))) KnownVertex := by
  apply (Scan.range ((Calc.const X 3).mul h.m)).flat (fun b j =>
    (List.range (14*(a b).a j)).flatMap fun k => itemRoles.map (Vertex.item j (k+1)))
  intro β Y π e j hj hm
  have wt := (h.lift e).weight hj (fun b => List.mem_range.mp (hm b))
  apply (Scan.range ((Calc.const Y 14).mul wt)).flat
    (fun b k => itemRoles.map (Vertex.item (j b) (k+1)))
  intro γ Z σ d k hk _
  apply (Scan.const Z itemRoles).map (fun c g => Vertex.item (j (σ c)) (k c+1) g)
  intro δ D τ w g hg _
  obtain ⟨g₀,hg⟩ := hg
  rw [funext hg]
  exact .itm _ (Calc.lift hj (d.trans w)) ((Calc.lift hk w).add (Calc.const D 1))


theorem Input.bodyVertices (h : Input X a) :
    Scan X (fun b => vertices (a b)) KnownVertex :=
  h.clockVertices.append h.itemVertices

theorem Input.block (h : Input X a) :
    Scan X (fun b => Reduction.block (a b)) KnownAtom := by
  have dummies : Scan X (fun _ => roles.map Atom.dummy) KnownAtom := by
    apply (Scan.const X roles).map (fun _ => Atom.dummy)
    rintro β Y π e g ⟨g₀,hg⟩ _
    rw [funext hg]
    exact .dummy _
  have body : Scan X (fun b => (vertices (a b)).map Atom.body) KnownAtom := by
    apply h.bodyVertices.map (fun _ => Atom.body)
    exact fun _ _ hv _ => .body hv
  have probes : Scan X (fun _ => tests.map Atom.probe) KnownAtom := by
    apply (Scan.const X tests).map (fun _ => Atom.probe)
    rintro β Y π e t ⟨t₀,ht⟩ _
    rw [funext ht]
    exact .probe _
  have last : Scan X (fun _ => [Atom.universal]) KnownAtom :=
    Scan.one (X := X) (v := fun _ => Atom.universal) (P := KnownAtom) (fun _ => .universal)
  exact ((dummies.append body).append probes).append last

theorem Input.output (h : Input X a) :
    Scan X (fun b => Reduction.output (a b)) KnownName := by
  unfold Reduction.output
  apply (Scan.range (Calc.const X 137)).flat
    (fun b c => (Reduction.block (a b)).map (fun v => (c,v)))
  intro β Y π e c hc _
  apply (h.lift e).block.map (fun b v => (c b,v))
  intro γ Z σ d v hv _
  exact ⟨Calc.lift (f := c) hc d,hv⟩

end Lax334601Proofs.Machine
