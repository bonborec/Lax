import Lax334601Proofs.CW7.Separate

/-! The six-cycle at a leaf. In fact no collection satisfying the
multi-job hypotheses can be placed here. -/

namespace Lax334601Proofs.CW7.Leaf
set_option autoImplicit false
open Vertex

inductive Node where
  | pole (b t : Bool)
  | peg (t : Bool)

def hue : Node → Bool
  | .pole b _ => b
  | .peg t => t

def aux : Node → Bool
  | .pole _ _ => false
  | .peg _ => true

def edge : Rel Node
  | .pole b t, .pole c s => b = c ∧ t ≠ s
  | .peg t, .pole _ s | .pole _ s, .peg t => t = s
  | .peg _, .peg _ => False

def sees : Node → Bool → Prop
  | .pole _ t, w => t = true ∨ w = true
  | .peg _, _ => True

theorem mixed (b : Bool) : PartialN sees (.pole b false) :=
  ⟨⟨true,.inr rfl⟩,⟨false,by simp [sees]⟩⟩

def board : Board where
  B := Node
  W := Bool
  w := false
  hue := hue
  aux := aux
  edge := edge
  sees := sees
  clean := by rintro (_|_) h w <;> simp_all [aux,sees]
  spare b := ⟨.peg b,rfl,rfl⟩
  solid b := ⟨.pole b true,rfl,rfl,fun _ => .inl rfl⟩
  mixed b := ⟨.pole b false,rfl,mixed b⟩
  anchor := by
    intro s h x
    have e (b t : Bool) : s (.pole b false) = s (.pole b t) := by
      cases t
      · rfl
      · exact h _ _ ⟨rfl,Bool.false_ne_true⟩
    cases x with
    | pole b t => exact ⟨.pole b false,e _ _,mixed b⟩
    | peg t => exact ⟨.pole false false,(e _ t).trans (h _ _ rfl),mixed _⟩

abbrev V (J : Jobs) := Vertex board J
variable {J : Jobs} {S : J.V → Prop}
abbrev pole (b t : Bool) : V J := .body (Node.pole b t)
abbrev peg (t : Bool) : V J := .body (Node.peg t)
abbrev w : V J := .wall false
def rest (S : J.V → Prop) : V J → Prop
  | .wall u => u = (false : Bool)
  | .job v => S v
  | .body _ => True

abbrev Last (S : J.V → Prop) := Cut (Vertex.adj (A := board)) (rest S) output

theorem live (j : Several J S) : Live (rest S) output := by
  intro c
  fin_cases c
  · exact ⟨pole false false,trivial,rfl⟩
  · exact ⟨pole true false,trivial,rfl⟩
  · exact ⟨peg false,trivial,rfl⟩
  · exact ⟨peg true,trivial,rfl⟩
  · exact ⟨w,rfl,rfl⟩
  · obtain ⟨v,hv,cv⟩ := j.hasC
    exact ⟨.job v,hv,by change (J.col v).elim 5 paint = 5; rw [cv]; rfl⟩

theorem job_paint (v : J.V) {b : Bool} (h : J.col v = some b) :
    output (A := board) (J := J) (.job v) = paint b := by
  change (J.col v).elim 5 paint = _
  rw [h]; rfl

theorem job_center (v : J.V) (h : J.col v = none) :
    output (A := board) (J := J) (.job v) = 5 := by
  change (J.col v).elim 5 paint = _
  rw [h]; rfl

variable (j : Several J S) (q : Last S)
include j q

theorem job_edge (v u : J.V) (hv : S v) (hu : S u) (e : J.edge v u) :
    q.side (.job v) = q.side (.job u) := by
  have x : rest S (.job v) := hv
  have y : rest S (.job u) := hu
  cases cv : J.col v with
  | none =>
    have ne : paint false ≠ 5 := by decide
    cases cu : J.col u with
    | none => exact (j.apart _ _ hv hu cv cu e).elim
    | some b =>
      rcases q.either (live j) (i := paint b) (j := 5) (by cases b <;> decide) with g|g
      · exact q.stayR (v := pole b false) x y trivial e id
          (g trivial y rfl (job_paint u cu))
      · obtain ⟨w',hw,cw,_,miss⟩ := j.other u hu
        have z : rest S (.job w') := hw
        exact q.stayL x y z e miss (g z x (job_center _ cw) (job_center _ cv))
  | some b =>
    cases cu : J.col u with
    | none =>
      rcases q.either (live j) (i := paint b) (j := 5) (by cases b <;> decide) with g|g
      · exact q.stayL (u := pole b false) x y trivial e id
          (g trivial x rfl (job_paint v cv))
      · obtain ⟨w',hw,cw,miss,_⟩ := j.other v hv
        have z : rest S (.job w') := hw
        exact q.stayR x y z e miss (g z y (job_center _ cw) (job_center _ cu))
    | some c =>
      by_cases h : paint b = paint c
      · by_contra hn
        obtain ⟨ne,k⟩ := q.cross x y e hn
        have p : rest S (pole c false) := trivial
        rcases (q.full (live j) x y ((job_paint _ cv).trans h) (job_paint _ cu) ne).2 _ p rfl
          with a|a
        · exact k p y a rfl
        · exact k x p rfl a
      · rcases q.either (live j) h with g|g
        · exact q.stayL (u := pole b false) x y trivial e id (g trivial x rfl (job_paint v cv))
        · exact q.stayR (v := pole c false) x y trivial e id (g trivial y rfl (job_paint u cu))

omit j in
theorem intact (b : Bool) (g : q.Intact (paint b)) :
    ∀ t, q.side (peg t) = q.side w := by
  have pw : rest S w := rfl
  have same (s t) : q.lab (pole b s) = q.lab (pole b t) := g trivial trivial rfl rfl
  have up : q.side (pole b true) = q.side w :=
    q.stayL trivial pw (u := pole b false) trivial (.inl rfl) (by
      change ¬ (false = true ∨ false = true)
      simp) (same _ _)
  have link (t) : q.side (pole b t) = q.side w := by
    cases t
    · by_contra ne
      have ne' : q.side (pole b false) ≠ q.side (pole b true) := fun h => ne (h.trans up)
      exact (q.cross (x := pole b false) (y := pole b true) trivial trivial
        ⟨rfl,Bool.false_ne_true⟩ ne').1 (same _ _)
    · exact up
  intro t
  exact (q.stayR (x := peg t) (y := pole b t) (v := pole b (!t))
    trivial trivial trivial rfl (show ¬ t = !t by simp) (same _ _)).trans (link _)

theorem poles (pegs : ∀ t, q.side (peg t) = q.side w) (b t : Bool) :
    q.side (pole b t) = q.side w := by
  obtain ⟨v,hv,_⟩ := j.hasC
  obtain ⟨u,hu,_,cu⟩ := j.meet (fun _ => false) (by intros; rfl) v hv b
  have y : rest S (.job u) := hu
  have same (s) (e : q.lab (.job u) = q.lab (pole b s)) : q.side (pole b s) = q.side w :=
    (q.stayL (x := pole b s) (y := peg s) trivial trivial y rfl id e).trans (pegs _)
  by_cases h : q.lab (pole b (!t)) = q.lab (pole b t)
  · exact (q.stayL (x := pole b t) (y := peg t) (u := pole b (!t)) trivial trivial trivial
      rfl (show ¬ t = !t by simp) h).trans (pegs _)
  rcases (q.full (live j) (i := paint b) (x := pole b (!t)) (y := pole b t)
      trivial trivial rfl rfl h).2 _ y (job_paint _ cu) with d|d
  · exact (q.stayR (x := pole b t) (y := pole b (!t)) trivial trivial y
      ⟨rfl,by simp⟩ id d).trans (same _ d)
  · exact same _ d

theorem fixed (b : Bool) (g : q.Intact (paint b)) : False := by
  have pegs := intact q b g
  apply q.flat_false (i := q.side w)
  rintro (v|t|u) h
  · cases v with
    | pole c s => exact poles j q pegs c s
    | peg s => exact pegs _
  · change t = (false : Bool) at h
    subst t; rfl
  · obtain ⟨u',hu',e,c⟩ := j.meet (fun x => q.side (.job x)) (job_edge j q) u h b
    have y : rest S (.job u') := hu'
    exact e.symm.trans (q.stayL (u := pole b false) (y := w) y rfl trivial
      (show J.col u' ≠ none by simp [c])
      (show ¬ (false = true ∨ false = true) by simp) (g trivial y rfl (job_paint _ c)))

omit q in
theorem impossible : ¬ Feasible board J S := by
  intro h
  have g : Good Vertex.adj (rest S) output := by
    apply Good.pull h (f := id) Function.injective_id
    · rintro (_|_|_) hx <;> trivial
    · intros; rfl
    · exact fun _ _ _ _ e => e
  obtain ⟨q⟩ := g.last (live j).many
  rcases q.either (live j) (i := 0) (j := 1) (by decide) with b|b
  · exact fixed j q false b
  · exact fixed j q true b

end Lax334601Proofs.CW7.Leaf
