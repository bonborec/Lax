import Lax334601Proofs.CW7.Peel

/-! Detaching the four-vertex path forces the two red classes. -/
namespace Lax334601Proofs.CW7.Branch
set_option autoImplicit false
open Vertex Early

variable {a : Bool → Board} {J : Jobs} {S : J.V → Prop}

def left (S : J.V → Prop) : V a J → Prop
  | .job v => S v
  | .body (.old _ _ : Body a) => True
  | .wall _ => True
  | _ => False

def red (i : Bool) : Color := if i then 2 else 0
def routeMark (p : V a J → Bool) (x : V a J) : Color :=
  if path.mark x = 0 then red (p x) else path.mark x

/-- Only the completeness constraints are needed. Red jobs and universal
red vertices can in principle take either part. -/
def Routed (p : V a J → Bool) : Prop :=
  ∀ i v, (a i).hue v = false → ∀ w, Adj (J := J) (old i v) (wall (!(p (old i v))) w)

theorem detach_path (j : Several J S) (g : Row (a := a) path S) :
    ∃ p : V a J → Bool, Routed p ∧ Good Adj (left S) (routeMark p) := by
  obtain ⟨q⟩ := g.last (path.live j).many
  obtain ⟨r,k⟩ := flat j q
  have cut : q.side (xx false) ≠ r := by
    intro h
    apply q.flat_false (i := r)
    rintro (v|⟨i,w⟩|u) hv
    · cases v with
      | old i v => exact k.body _ _
      | x i => exact (path_stays j q i).1.trans h
      | d i => exact (path_stays j q i).2.trans h
      | z => exact ((show path ≠ path from hv) rfl).elim
      | e => cases (show path = start from hv)
    · exact k.clock _ _
    · exact k.work _ hv
  have sub : ∀ x, left (a := a) S x → path.active S x := by
    rintro (v|_|_) h
    · cases v <;> trivial
    · trivial
    · exact h
  have link (i : Bool) {v} (hv : path.active S v) (eq : q.lab v = q.lab (xx i))
      (w : (a (!i)).W) : Adj v (wall (!i) w) := by
    have d : q.side (xx i) ≠ q.side (wall (!i) w) :=
      fun h => cut ((path_stays j q i).1.symm.trans (h.trans (k.clock _ _)))
    exact (q.cross (x := xx i) (y := wall (!i) w) trivial trivial
      (show i ≠ !i by simp) d).2 hv trivial eq rfl
  have ne : q.lab (xx false) ≠ q.lab (xx true) :=
    fun e => (link true (v := xx false) trivial e (a false).w) rfl
  let p (x : V a J) := decide (q.lab x = q.lab (xx true))
  refine ⟨p,?_,q.step sub ?_⟩
  · intro i v h w
    have m : path.mark (old (a := a) (J := J) i v) = 0 := congrArg paint h
    have part : q.lab (old i v) = q.lab (xx (p (old i v))) := by
      unfold p
      by_cases e : q.lab (old i v) = q.lab (xx true)
      · simp [e]
      · simp only [decide_eq_false e]
        exact ((q.full (path.live j) (x := xx false) (y := xx true) trivial trivial
          rfl rfl ne).2 (old i v) trivial m).resolve_right e
    exact link _ (v := old i v) trivial part w
  · intro x y hx hy eq
    unfold routeMark p
    rw [eq,q.ref (sub _ hx) (sub _ hy) eq]

namespace Routed
variable {p : V a J → Bool} (k : Routed p)
include k

theorem spare (i) (v : (a i).B) (h : (a i).hue v = false) (hv : (a i).aux v = true) :
    p (old i v) = !i := by
  have ne : p (old i v) ≠ i := by
    intro e
    have c := k i v h
    rw [e] at c
    have bad := (old_other _ _ _).mp (c (a (!i)).w)
    exact Bool.false_ne_true (bad.symm.trans hv)
  cases i <;> cases f : p (old _ v) <;> grind

theorem mixed (i) (v : (a i).B) (h : (a i).hue v = false) (hv : PartialN (a i).sees v) :
    p (old i v) = i := by
  obtain ⟨w,hw⟩ := hv.2
  have ne : p (old i v) ≠ !i := by
    intro e
    have c := k i v h
    rw [e,Bool.not_not] at c
    exact hw ((old_wall _ _ _).mp (c w))
  cases i <;> cases f : p (old _ v) <;> grind

omit k in
theorem red_old (p : V a J → Bool) (i) (v : (a i).B) (h : (a i).hue v = false) :
    routeMark p (old i v) = red (p (old i v)) :=
  if_pos (congrArg paint h)

omit k in
theorem blue (p : V a J → Bool) : Together S (routeMark p) true where
  body i v h := by
    have e : path.mark (J := J) (a := a) (old i v) = 1 := congrArg paint h
    unfold routeMark
    rw [e]
    rfl
  work v _ h := by
    have e : path.mark (a := a) (job v) = 1 := by
      change (J.col v).elim 5 paint = 1
      rw [h]; rfl
    unfold routeMark
    rw [e]
    rfl

theorem spare_at (i : Bool) :
    ∃ d, (a (!i)).aux d = true ∧ routeMark p (old (!i) d) = red i := by
  obtain ⟨d,h,c⟩ := (a (!i)).spare false
  exact ⟨d,c,by rw [red_old p _ _ h,k.spare _ _ h c,Bool.not_not]⟩

theorem double_red (i : Bool) : Double (routeMark p) (red i) := by
  intro b
  by_cases e : b = i
  · subst b
    obtain ⟨v,h,c⟩ := (a i).mixed false
    exact ⟨v,by rw [red_old p _ _ h,k.mixed _ _ h c]⟩
  have eq : b = !i := by cases b <;> cases i <;> grind
  subst b
  obtain ⟨d,_,m⟩ := k.spare_at i
  exact ⟨d,m⟩

omit k in
theorem double_blue (p : V a J → Bool) : Double (routeMark p) 1 := by
  intro i
  obtain ⟨u,h,_⟩ := (a i).spare true
  exact ⟨u,(blue (S := fun _ => True) p).body _ _ h⟩

theorem live (j : Several J S) : Live (left S) (routeMark p) := by
  obtain ⟨r,hr⟩ := k.double_red false false
  obtain ⟨r',hr'⟩ := k.double_red true false
  obtain ⟨b,hb⟩ := double_blue p false
  obtain ⟨v,hv,cv⟩ := j.hasC
  intro c
  fin_cases c
  · exact ⟨old false r,trivial,hr⟩
  · exact ⟨old false b,trivial,hb⟩
  · exact ⟨old false r',trivial,hr'⟩
  · exact ⟨w0 true,trivial,rfl⟩
  · exact ⟨w0 false,trivial,rfl⟩
  · have e : path.mark (a := a) (job v) = 5 := by
      change (J.col v).elim 5 paint = 5
      rw [cv]; rfl
    exact ⟨job v,hv,by unfold routeMark; rw [e]; rfl⟩

theorem frame (j : Several J S) : Frame S (left S) (routeMark p) where
  live := k.live j
  body _ _ := trivial
  clock _ _ := trivial
  work _ h := h
  doubleB i v := by
    cases h : (a i).hue v
    · rw [red_old _ _ _ h]
      exact k.double_red _
    · rw [(blue (S := S) p).body _ _ h]
      exact double_blue _
  doubleJ v hv c := by
    cases h : J.col v with
    | none => contradiction
    | some b =>
      cases b
      · have e : path.mark (a := a) (job v) = 0 := (path.together false).work _ hv h
        rw [routeMark,if_pos e]
        exact k.double_red _
      · rw [(blue (S := S) p).work _ hv h]
        exact double_blue _
  center v _ := by
    change ((if (J.col v).elim 5 paint = (0 : Color) then red (p (job v))
      else (J.col v).elim 5 paint) = 5 ↔ J.col v = none)
    generalize J.col v = c
    generalize p (job v) = i
    cases c with
    | none => cases i <;> decide
    | some b => cases b <;> cases i <;> decide
  common i _ := by cases i <;> rfl
  distinct i v := by
    change (if paint ((a i).hue v) = 0 then red (p (old i v)) else paint ((a i).hue v))
      ≠ (if path.wm i = 0 then red (p (w0 i)) else path.wm i)
    generalize (a i).hue v = h
    generalize p (old i v) = b
    generalize p (w0 i) = d
    cases i <;> cases h <;> cases b <;> cases d <;> decide
  protect i v m := by
    cases h : (a i).hue v
    · rw [red_old _ _ _ h,k.mixed _ _ h m]
      exact k.spare_at _
    · obtain ⟨d,hd,cd⟩ := (a (!i)).spare true
      have b := blue (S := S) p
      exact ⟨d,cd,(b.body _ _ hd).trans (b.body _ _ h).symm⟩

end Routed
end Lax334601Proofs.CW7.Branch
