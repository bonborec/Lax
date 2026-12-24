import Lax334601Proofs.CW7.Frame

/-! The first three rows, with the path still present. -/

namespace Lax334601Proofs.CW7
set_option autoImplicit false

theorem Cut.step {V A B : Type} {E : Rel V} {P Q : V → Prop} {c : V → A} {d : V → B}
    (q : Cut E P c) (sub : ∀ x, Q x → P x)
    (out : Refines Q q.lab d) : Good E Q d := by
  exact ⟨_,q.tree.pull (f := id) Function.injective_id sub (fun _ _ _ _ => Iff.rfl),out⟩

namespace Branch
open Vertex
variable {a : Bool → Board} {J : Jobs} {S : J.V → Prop}

inductive Early where | start | guard | path

namespace Early

def active (t : Early) (S : J.V → Prop) : V a J → Prop
  | .job v => S v
  | .body (.e : Body a) => t = start
  | .body (.z : Body a) => t ≠ path
  | _ => True

def wm (t : Early) (i : Bool) : Color :=
  match t, i with
  | path, true => 3
  | _, _ => 4

def mark (t : Early) : V a J → Color
  | .body (.old i v : Body a) => paint ((a i).hue v)
  | .body (.x _ : Body a) => 0
  | .body (.d _ : Body a) => 2
  | .body (.z : Body a) => match t with | start => 1 | _ => 3
  | .body (.e : Body a) => 3
  | .wall (⟨i,_⟩ : Wall a) => t.wm i
  | .job v => (J.col v).elim 5 paint

variable (t : Early)

theorem together (b : Bool) : Together S (mark (a := a) t) b where
  body i v h := congrArg paint h
  work v _ h := by change (J.col v).elim 5 paint = _; rw [h]; rfl

theorem double (b : Bool) : Double (mark (a := a) (J := J) t) (paint b) := by
  intro i
  obtain ⟨u,h,_⟩ := (a i).spare b
  exact ⟨u,congrArg paint h⟩

theorem live (j : Several J S) : Live (active (a := a) t S) t.mark := by
  obtain ⟨r,hr⟩ := double (a := a) (J := J) t false false
  obtain ⟨b,hb⟩ := double (a := a) (J := J) t true false
  obtain ⟨v,hv,cv⟩ := j.hasC
  intro k
  fin_cases k
  · exact ⟨old false r,trivial,hr⟩
  · exact ⟨old false b,trivial,hb⟩
  · exact ⟨dd false,trivial,rfl⟩
  · cases t with
    | start => exact ⟨ee,rfl,rfl⟩
    | guard => exact ⟨zz,(show guard ≠ path from fun e => by cases e),rfl⟩
    | path => exact ⟨w0 true,trivial,rfl⟩
  · exact ⟨w0 false,trivial,by cases t <;> rfl⟩
  · exact ⟨job v,hv,by change (J.col v).elim 5 paint = 5; rw [cv]; rfl⟩

theorem frame (j : Several J S) : Frame S (active (a := a) t S) t.mark where
  live := t.live j
  body _ _ := trivial
  clock _ _ := trivial
  work _ h := h
  doubleB i v := t.double ((a i).hue v)
  doubleJ v _ c := by
    change Double _ ((J.col v).elim 5 paint)
    cases e : J.col v
    · contradiction
    · exact t.double _
  center v _ := by
    change ((J.col v).elim 5 paint = 5 ↔ J.col v = none)
    cases J.col v with
    | none => exact iff_of_true rfl rfl
    | some b => cases b <;> decide
  common _ _ := rfl
  distinct i v := by
    change paint ((a i).hue v) ≠ t.wm i
    cases t <;> cases i <;> cases (a _).hue v <;> decide
  protect i v _ := by
    obtain ⟨d,h,c⟩ := (a (!i)).spare ((a i).hue v)
    exact ⟨d,c,congrArg paint h⟩

abbrev Last (t : Early) (S : J.V → Prop) := Cut (Adj (a := a)) (t.active S) t.mark

variable {t} (j : Several J S) (q : Last (a := a) t S)
include j q

theorem flat : ∃ r, Frame.Flat S q r := by
  have f := frame (a := a) t j
  rcases q.either f.live (i := 0) (j := 1) (by decide) with h|h
  · exact f.flat q j (t.together false) h
  · exact f.flat q j (t.together true) h

theorem path_stays (i : Bool) :
    q.side (xx i) = q.side (xx false) ∧ q.side (dd i) = q.side (xx false) := by
  have f := frame (a := a) t j
  have mid : q.side (xx i) = q.side (xx false) := by
    cases i
    · rfl
    · exact f.horizontal q trivial trivial (by exact Bool.false_ne_true.symm)
        (t.double false) (t.double false) (away_x _) (away_x _)
  refine ⟨mid,Eq.trans (b := q.side (xx i)) ?_ mid⟩
  rcases q.either f.live (i := 0) (j := 2) (by decide) with h|h
  · obtain ⟨d,hd⟩ := (t.double (a := a) (J := J) false) false
    exact q.stayR trivial trivial (f.body _ _) rfl id (h (f.body _ _) trivial hd rfl)
  · exact q.stayL (u := dd (!i)) trivial trivial trivial rfl
      (show ¬ i = !i by simp) (h trivial trivial rfl rfl)

/-- With an undivided clock, the path and the blue guard stay attached. -/
theorem partial_link (ht : t ≠ path) {r} (k : Frame.Flat S q r) (b : Bool)
    {x} (hx : t.active S x) (mx : t.mark x = paint b) (e : Adj x (w0 false))
    (miss : ¬ Adj x (w0 true)) : q.side x = r := by
  have f := frame (a := a) t j
  refine Eq.trans ?_ (k.clock false (a false).w)
  rcases q.either f.live (i := paint b) (j := 4) (by cases b <;> decide) with g|g
  · exact f.link q (t.together b) g hx mx _ _ e
  · have cw : t.wm true = 4 := by cases t <;> first | rfl | contradiction
    have cw' : t.wm false = 4 := by cases t <;> rfl
    exact q.stayR hx (f.clock _ _) (f.clock _ _) e miss (g (f.clock _ _) (f.clock _ _) cw cw')

theorem path_link (ht : t ≠ path) {r} (k : Frame.Flat S q r) :
    q.side (xx false) = r :=
  (path_stays j q true).1.symm.trans
    (partial_link j q ht k false (x := xx true) trivial rfl (Ne.symm Bool.false_ne_true) (fun h => h rfl))

end Early

end Branch
end Lax334601Proofs.CW7
