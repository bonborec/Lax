import Lax334601Proofs.CW7.Background

/-!
Shared connectivity arguments for all four rows. Equality of sides means
that a last union cannot cut a given edge, regardless of earlier joins.
-/
namespace Lax334601Proofs.CW7.Branch
set_option autoImplicit false

abbrev V (a : Bool → Board) (J : Jobs) := Vertex (board a) J
variable {a : Bool → Board} {J : Jobs} {S : J.V → Prop}

abbrev old (i) (v : (a i).B) : V a J := .body (Body.old (a := a) i v)
abbrev wall (i) (w : (a i).W) : V a J := .wall (⟨i,w⟩ : Wall a)
abbrev job (v : J.V) : V a J := .job v
abbrev xx (i : Bool) : V a J := .body (Body.x (a := a) i)
abbrev dd (i : Bool) : V a J := .body (Body.d (a := a) i)
abbrev zz : V a J := .body (Body.z (a := a))
abbrev ee : V a J := .body (Body.e (a := a))
abbrev Adj : Rel (V a J) := Vertex.adj
abbrev w0 (i : Bool) : V a J := wall i (a i).w

@[simp] theorem old_edge (i) (v u : (a i).B) :
    Adj (a := a) (J := J) (old i v) (old i u) ↔ (a i).edge v u :=
  edge_self i v u
@[simp] theorem old_wall (i) (v : (a i).B) (w : (a i).W) :
    Adj (a := a) (J := J) (old i v) (wall i w) ↔ (a i).sees v w :=
  sees_self i v w
@[simp] theorem old_other (i) (v : (a i).B) (w : (a (!i)).W) :
    Adj (a := a) (J := J) (old i v) (wall (!i) w) ↔ (a i).aux v = false :=
  sees_other i v w
@[simp] theorem other_old (i) (v : (a (!i)).B) (w : (a i).W) :
    Adj (a := a) (J := J) (old (!i) v) (wall i w) ↔ (a (!i)).aux v = false :=
  other_sees i v w

def Double (m : V a J → Color) (c : Color) : Prop :=
  ∀ i, ∃ v, m (old i v) = c

def Away (x : V a J) : Prop :=
  ∃ i, ∀ v, ¬ Adj x (old i v) ∧ ¬ Adj (old i v) x

theorem away_old (i) (v : (a i).B) : Away (a := a) (J := J) (old i v) := by
  refine ⟨!i,fun w => ?_⟩
  change ¬ edge (a := a) (.old i v) (.old (!i) w) ∧ ¬ edge (a := a) (.old (!i) w) (.old i v)
  simp [edge]

theorem away_job (v : J.V) : Away (a := a) (J := J) (job v) :=
  ⟨false,fun _ => ⟨id,id⟩⟩

theorem away_x (i) : Away (a := a) (J := J) (xx i) :=
  ⟨false,fun _ => ⟨id,id⟩⟩

/-- Conditions holding on all four rows after the indicated deletions. -/
structure Frame (S : J.V → Prop) (P : V a J → Prop) (m : V a J → Color) : Prop where
  live : Live P m
  body : ∀ i v, P (old i v)
  clock : ∀ i w, P (wall i w)
  work : ∀ v, S v → P (job v)
  doubleB : ∀ i v, Double m (m (old i v))
  doubleJ : ∀ v, S v → J.col v ≠ none → Double m (m (job v))
  center : ∀ v, S v → (m (job v) = 5 ↔ J.col v = none)
  common : ∀ i w, m (wall i w) = m (w0 i)
  distinct : ∀ i v, m (old i v) ≠ m (w0 i)
  protect : ∀ i v, PartialN (a i).sees v →
    ∃ d, (a (!i)).aux d = true ∧ m (old (!i) d) = m (old i v)

/-- An entire hue, including its auxiliaries and all its job vertices,
occupies a single class. -/
structure Together (S : J.V → Prop) (m : V a J → Color) (b : Bool) : Prop where
  body : ∀ i v, (a i).hue v = b → m (old i v) = Vertex.paint b
  work : ∀ v, S v → J.col v = some b → m (job v) = Vertex.paint b

variable {P : V a J → Prop} {m : V a J → Color}

namespace Frame
variable (f : Frame S P m) (q : Cut Adj P m)
include f q

/-- The nonedges between the two bodies prevent a complete join
between the halves of a single split as well as across output classes. -/
theorem horizontal {x y : V a J} (hx : P x) (hy : P y) (e : Adj x y)
    (dx : Double m (m x)) (dy : Double m (m y)) (ax : Away x) (ay : Away y) :
    q.side x = q.side y := by
  by_contra hn
  obtain ⟨ne,k⟩ := q.cross hx hy e hn
  obtain ⟨i,hi⟩ := ax
  obtain ⟨j,hj⟩ := ay
  by_cases same : m y = m x
  · have cover := (q.full f.live hx hy rfl same ne).2
    obtain ⟨u,eu⟩ := dx false
    obtain ⟨v,ev⟩ := dx true
    have no : ¬ Adj (J := J) (a := a) (old false u) (old true v) :=
      fun (h : ∃ t : false = true, _) => Bool.false_ne_true h.choose
    have no' : ¬ Adj (J := J) (a := a) (old true v) (old false u) :=
      fun (h : ∃ t : true = false, _) => Bool.false_ne_true h.choose.symm
    rcases cover _ (f.body _ _) eu with a0|a0 <;>
      rcases cover _ (f.body _ _) ev with a1|a1
    · cases j
      · exact (hj u).2 (k (f.body _ _) hy a0 rfl)
      · exact (hj v).2 (k (f.body _ _) hy a1 rfl)
    · exact no (k (f.body _ _) (f.body _ _) a0 a1)
    · exact no' (k (f.body _ _) (f.body _ _) a1 a0)
    · cases i
      · exact (hi u).1 (k hx (f.body _ _) rfl a0)
      · exact (hi v).1 (k hx (f.body _ _) rfl a1)
  · rcases q.either f.live same with g|g
    · obtain ⟨u,hu⟩ := dy i
      exact (hi u).1 (k hx (f.body _ _) rfl (g (f.body _ _) hy hu rfl))
    · obtain ⟨u,hu⟩ := dx j
      exact (hj u).2 (k (f.body _ _) hy (g (f.body _ _) hx hu rfl) rfl)

theorem body_edge (i) (v u : (a i).B) (h : (a i).edge v u) :
    q.side (old i v) = q.side (old i u) :=
  f.horizontal q (f.body _ _) (f.body _ _) ((old_edge _ _ _).mpr h)
    (f.doubleB _ _) (f.doubleB _ _) (away_old _ _) (away_old _ _)

theorem job_edge (j : Several J S) (v u : J.V) (hv : S v) (hu : S u) (h : J.edge v u) :
    q.side (job v) = q.side (job u) := by
  have x := f.work _ hv
  have y := f.work _ hu
  by_cases cv : J.col v = none
  · have cu := fun e => j.apart _ _ hv hu cv e h
    rcases q.either f.live (mt (f.center u hu).mp cu) with g|g
    · obtain ⟨w,hw⟩ := f.doubleJ u hu cu false
      exact q.stayR x y (f.body _ _) h id (g (f.body _ _) y hw rfl)
    · obtain ⟨w,hw,cw,_,miss⟩ := j.other u hu
      exact q.stayL x y (f.work _ hw) h miss
        (g (f.work _ hw) x ((f.center _ hw).mpr cw) ((f.center _ hv).mpr cv))
  by_cases cu : J.col u = none
  · rcases q.either f.live (mt (f.center v hv).mp cv) with g|g
    · obtain ⟨w,hw⟩ := f.doubleJ v hv cv false
      exact q.stayL x y (f.body _ _) h id (g (f.body _ _) x hw rfl)
    · obtain ⟨w,hw,cw,miss,_⟩ := j.other v hv
      exact q.stayR x y (f.work _ hw) h miss
        (g (f.work _ hw) y ((f.center _ hw).mpr cw) ((f.center _ hu).mpr cu))
  exact f.horizontal q x y h (f.doubleJ _ hv cv) (f.doubleJ _ hu cu) (away_job _) (away_job _)

theorem anchor (i) (v : (a i).B) :
    ∃ w, q.side (old i v) = q.side (wall i w) := by
  obtain ⟨u,su,pu⟩ := (a i).anchor (fun x => q.side (old i x)) (f.body_edge q i) v
  obtain ⟨w,hw⟩ := pu.1
  refine ⟨w,su.symm.trans ?_⟩
  have e := (old_wall (J := J) i u w).mpr hw
  rcases q.either f.live (f.distinct i u) with g|g
  · obtain ⟨d,hd,md⟩ := f.protect i u pu
    exact q.stayL (f.body _ _) (f.clock _ _) (f.body _ _) e
      (by rw [other_old,hd]; decide) (g (f.body _ _) (f.body _ _) md rfl)
  · obtain ⟨w',hw'⟩ := pu.2
    exact q.stayR (f.body _ _) (f.clock _ _) (f.clock _ _) e
      (mt (old_wall _ _ _).mp hw') (g (f.clock _ _) (f.clock _ _) (f.common _ _) (f.common _ _))

/-- The bodies, jobs and clocks all lie on the same side as long as
one of the two hues is unsplit. -/
structure Flat (S : J.V → Prop) (q : Cut (Adj (a := a)) P m) (r : Bool) : Prop where
  body : ∀ i v, q.side (old i v) = r
  clock : ∀ i w, q.side (wall i w) = r
  work : ∀ v, S v → q.side (job v) = r

theorem link {b : Bool} (t : Together S m b) (g : q.Intact (Vertex.paint b))
    {x} (hx : P x) (mx : m x = Vertex.paint b) (i) (w : (a i).W)
    (e : Adj x (wall i w)) : q.side x = q.side (wall i w) := by
  obtain ⟨d,hd,ad⟩ := (a (!i)).spare b
  exact q.stayL hx (f.clock _ _) (f.body (!i) d) e (by rw [other_old,ad]; decide)
    (g (f.body _ _) hx (t.body _ _ hd) mx)

theorem flat (j : Several J S) {b : Bool} (t : Together S m b)
    (g : q.Intact (Vertex.paint b)) : ∃ r, Flat S q r := by
  obtain ⟨x,hx,ax,solid⟩ := (a false).solid b
  have base (i) (w : (a i).W) : q.side (wall i w) = q.side (old false x) :=
    (f.link q t g (f.body _ _) (t.body _ _ hx) i w (old_solid _ _ ax solid ⟨i,w⟩)).symm
  refine ⟨_,?_,base,?_⟩
  · intro i v
    obtain ⟨w,e⟩ := f.anchor q i v
    exact e.trans (base _ _)
  · intro v hv
    obtain ⟨u,hu,e,c⟩ := j.meet (fun x => q.side (job x)) (f.job_edge q j) v hv b
    exact e.symm.trans ((f.link q t g (f.work _ hu) (t.work _ hu c) false (a false).w
      (show J.col u ≠ none by simp [c])).trans (base _ _))

end Frame
end Lax334601Proofs.CW7.Branch
