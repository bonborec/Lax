import Lax334601Proofs.Flat.Lists
import Lax334601Proofs.Ordinary.Graph

/-!
Flat names for the ordinary graph: block numbers and locations whose vertices are flat body,
wall and job names. The adjacency is the same case distinction as `Ordinary.adj`. A
translation of the vertices of a board and jobs that preserves outputs and adjacency
translates the ordinary graph.
-/

namespace Lax334601Proofs.CW7.Flat

set_option autoImplicit false

open Ordinary

/-- A flat job: arm or hub of a numbered item. -/
inductive FJ where
  | arm (i p : ℕ) (c : Shade)
  | hub (i : ℕ)

namespace FJ

def col : FJ → Option Bool
  | .arm _ _ c => c.col
  | .hub _ => some false

def edge : FJ → FJ → Prop
  | .arm i p c, .arm j q d => i = j ∧ p = q ∧ c.touch d
  | .hub i, .arm j _ d | .arm j _ d, .hub i => i = j ∧ d = .center
  | .hub _, .hub _ => False

end FJ

/-- A flat vertex of a board with jobs. -/
inductive FV where
  | body (x : FB)
  | wall (w : FW)
  | job (v : FJ)

namespace FV

def adj : FV → FV → Prop
  | .body x, .body y => x.edge y
  | .body x, .wall w | .wall w, .body x => x.sees w
  | .wall u, .wall w => u ≠ w
  | .job v, .wall _ | .wall _, .job v => v.col ≠ none
  | .job v, .job w => v.edge w
  | _, _ => False

def output : FV → Color
  | .body x => if x.aux then Vertex.auxPaint x.hue else Vertex.paint x.hue
  | .wall _ => 4
  | .job v => v.col.elim 5 Vertex.paint

end FV

/-- A flat location in a block. -/
inductive FLoc where
  | hv (x : FV)
  | y | z1 | z2 | f1 | f2 | h | g | u1 | u2 | u4
  | probe (p : Fin 7)

namespace FLoc

def role : FLoc → Role
  | hv x => roleOf x.output
  | y | z1 | z2 | f1 | f2 | u1 => .one
  | g | u2 => .two
  | h | probe _ => .three
  | u4 => .four

def reads : FLoc → Role → Bool
  | hv x, r => readsOf x.output r
  | z1, .four | z2, .four | f1, .four | f2, .four | g, .four => true
  | probe p, r => probeReads p r
  | _, _ => false

def front : FLoc → Bool
  | f1 | f2 | g => true
  | _ => false

def clock : FLoc → Bool
  | hv (.wall _) => true
  | _ => false

def ticks : FLoc → Bool
  | y | f1 | f2 | h | g => true
  | _ => false

def cyc : FLoc → FLoc → Bool
  | y, z1 | z1, y | z1, f1 | f1, z1 | f1, z2 | z2, f1 | z2, f2 | f2, z2 | f2, y | y, f2 => true
  | h, g | g, h => true
  | u4, f1 | f1, u4 | u4, f2 | f2, u4 | u4, g | g, u4 => true
  | _, _ => false

def inside : FLoc → FLoc → Prop
  | hv x, hv x' => FV.adj x x'
  | hv (.wall _), v => ticks v = true
  | v, hv (.wall _) => ticks v = true
  | hv _, _ | _, hv _ => False
  | v, w => cyc v w = true

end FLoc

/-- A flat vertex of the ordinary graph: a block number and a location. -/
abbrev Base := ℕ × FLoc

def flater (i : ℕ) (v : FLoc) (j : ℕ) (w : FLoc) : Prop :=
  w.reads v.role = true ∧ ¬ (j = i + 1 ∧ v.front = true ∧ w.clock = true)

def badj : Base → Base → Prop
  | (i, v), (j, w) =>
    if i = j then FLoc.inside v w else if i < j then flater i v j w else flater j w i v

/-! ## Symmetry and irreflexivity -/

theorem FKind.edge_symm : ∀ k k' : FKind, k.edge k' → k'.edge k := by
  rintro ((_ | _) | (_ | _) | _ | _) <;> rintro ((_ | _) | (_ | _) | _ | _) h <;>
    simp_all [FKind.edge]

theorem FKind.edge_irrefl : ∀ k : FKind, ¬ k.edge k := by
  rintro ((_ | _) | (_ | _) | _ | _) <;> simp [FKind.edge]

theorem leaf_edge_symm : ∀ k k' : Leaf.Node, Leaf.edge k k' → Leaf.edge k' k := by
  rintro (⟨_ | _, _ | _⟩ | (_ | _)) <;> rintro (⟨_ | _, _ | _⟩ | (_ | _)) h <;>
    simp_all [Leaf.edge]

theorem leaf_edge_irrefl : ∀ k : Leaf.Node, ¬ Leaf.edge k k := by
  rintro (⟨_ | _, _ | _⟩ | (_ | _)) <;> simp [Leaf.edge]

theorem FB.edge_symm : ∀ x y : FB, x.edge y → y.edge x
  | .fnode .., .fnode .., ⟨h1, h2, h3, h4, h5⟩ => ⟨h1.symm, h2.symm, h3.symm, h4.symm,
      FKind.edge_symm _ _ h5⟩
  | .lnode .., .lnode .., ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, leaf_edge_symm _ _ h3⟩

theorem FB.edge_irrefl : ∀ x : FB, ¬ x.edge x
  | .fnode .., ⟨_, _, _, _, h⟩ => FKind.edge_irrefl _ h
  | .lnode .., ⟨_, _, h⟩ => leaf_edge_irrefl _ h

theorem touch_symm' : ∀ a b : Shade, a.touch b → b.touch a := by
  intro a b h; cases a <;> cases b <;> simp_all [Shade.touch]

theorem FJ.edge_symm : ∀ x y : FJ, x.edge y → y.edge x
  | .arm .., .arm .., ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, touch_symm' _ _ h3⟩
  | .hub _, .arm .., h => h
  | .arm .., .hub _, h => h

theorem FJ.edge_irrefl : ∀ x : FJ, ¬ x.edge x
  | .arm _ _ c, ⟨_, _, h⟩ => by cases c <;> simp [Shade.touch] at h
  | .hub _, h => h

theorem FV.adj_symm : ∀ x y : FV, x.adj y → y.adj x
  | .body x, .body y, h => FB.edge_symm x y h
  | .body _, .wall _, h => h
  | .wall _, .body _, h => h
  | .wall _, .wall _, h => Ne.symm h
  | .job _, .wall _, h => h
  | .wall _, .job _, h => h
  | .job x, .job y, h => FJ.edge_symm x y h

theorem FV.adj_irrefl : ∀ x : FV, ¬ x.adj x
  | .body x, h => FB.edge_irrefl x h
  | .wall _, h => h rfl
  | .job x, h => FJ.edge_irrefl x h

theorem FLoc.inside_symm {v w : FLoc} (h : FLoc.inside v w) : FLoc.inside w v := by
  rcases v with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    rcases w with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [FLoc.inside] at h ⊢ <;>
    first
      | exact FV.adj_symm _ _ h
      | exact h

theorem FLoc.inside_irrefl (v : FLoc) : ¬ FLoc.inside v v := by
  rcases v with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [FLoc.inside] <;>
    first
      | exact FV.adj_irrefl _
      | (simp [FLoc.cyc])

theorem badj_symm : ∀ x y : Base, badj x y → badj y x := by
  rintro ⟨i, v⟩ ⟨j, w⟩ h
  simp only [badj] at h ⊢
  rcases lt_trichotomy i j with c | rfl | c
  · rw [if_neg c.ne, if_pos c] at h
    rw [if_neg c.ne', if_neg (Nat.lt_asymm c)]
    exact h
  · simp only [if_true] at h ⊢
    exact FLoc.inside_symm h
  · rw [if_neg c.ne', if_neg (Nat.lt_asymm c)] at h
    rw [if_neg c.ne, if_pos c]
    exact h

theorem badj_irrefl : ∀ x : Base, ¬ badj x x := by
  rintro ⟨i, v⟩ h
  simp only [badj, if_true] at h
  exact FLoc.inside_irrefl v h

/-! ## Translation -/

section
variable {A : Board} {J : Jobs} (fb : A.B → FB) (fw : A.W → FW) (fj : J.V → FJ)

def flatV : Vertex A J → FV
  | .body x => .body (fb x)
  | .wall w => .wall (fw w)
  | .job v => .job (fj v)

def flatLoc : Loc A J → FLoc
  | .hv x => .hv (flatV fb fw fj x)
  | .y => .y | .z1 => .z1 | .z2 => .z2 | .f1 => .f1 | .f2 => .f2 | .h => .h | .g => .g
  | .u1 => .u1 | .u2 => .u2 | .u4 => .u4
  | .probe p => .probe p

def flatBase {B : ℕ} (x : V B A J) : Base := (x.1.val, flatLoc fb fw fj x.2)

variable {fb fw fj}

/-- The translation of the vertices preserves outputs and adjacency. -/
structure Faithful (fb : A.B → FB) (fw : A.W → FW) (fj : J.V → FJ) : Prop where
  output : ∀ x, (flatV fb fw fj x).output = Vertex.output x
  adj : ∀ x y, FV.adj (flatV fb fw fj x) (flatV fb fw fj y) ↔ Vertex.adj x y
  inj : Function.Injective (flatV fb fw fj)

variable (F : Faithful fb fw fj)
include F

theorem Faithful.role (v : Loc A J) : (flatLoc fb fw fj v).role = v.role := by
  cases v <;> simp [flatLoc, FLoc.role, Loc.role, F.output]

theorem Faithful.reads (v : Loc A J) (r : Role) :
    (flatLoc fb fw fj v).reads r = v.reads r := by
  cases v <;> cases r <;> simp [flatLoc, FLoc.reads, Loc.reads, F.output]

omit F in
theorem flat_front (v : Loc A J) : (flatLoc fb fw fj v).front = v.front := by
  cases v <;> rfl

omit F in
theorem flat_clock (v : Loc A J) : (flatLoc fb fw fj v).clock = v.clock := by
  rcases v with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

theorem Faithful.inside_hv (x y : Vertex A J) :
    FLoc.inside (.hv (flatV fb fw fj x)) (.hv (flatV fb fw fj y)) ↔ Loc.inside (.hv x) (.hv y) :=
  F.adj x y

theorem Faithful.inside (v w : Loc A J) :
    FLoc.inside (flatLoc fb fw fj v) (flatLoc fb fw fj w) ↔ Loc.inside v w := by
  rcases v with x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    rcases w with y | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    first
      | exact F.inside_hv x y
      | (rcases x with _ | _ | _ <;> rfl)
      | (rcases y with _ | _ | _ <;> rfl)
      | rfl

theorem Faithful.base_adj {B : ℕ} (x y : V B A J) :
    Flat.badj (flatBase fb fw fj x) (flatBase fb fw fj y) ↔ Ordinary.adj x y := by
  obtain ⟨i, v⟩ := x
  obtain ⟨j, w⟩ := y
  simp only [flatBase, Flat.badj, Ordinary.adj, flater, later, Fin.ext_iff, Fin.lt_def, F.reads, F.role,
    flat_front, flat_clock, F.inside]

theorem Faithful.base_inj {B : ℕ} : Function.Injective (flatBase (B := B) fb fw fj) := by
  rintro ⟨i, v⟩ ⟨j, w⟩ h
  simp only [flatBase, Prod.mk.injEq] at h
  obtain ⟨hi, hv⟩ := h
  have : v = w := by
    rcases v with x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      rcases w with x' | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [flatLoc, reduceCtorEq, FLoc.hv.injEq, FLoc.probe.injEq] at hv <;>
      first | rfl | (subst hv; rfl) | rw [F.inj hv]
  rw [Fin.ext hi, this]

end

/-! ## Lists -/

def fixedLocs : List FLoc := [.y, .z1, .z2, .f1, .f2, .h, .g, .u1, .u2, .u4]

def locList (vs : List FV) : List FLoc :=
  vs.map .hv ++ (fixedLocs ++ (List.finRange 7).map .probe)

def baseList (blocks : ℕ) (vs : List FV) : List Base :=
  (List.range blocks).flatMap fun i => (locList vs).map (i, ·)

def vertList (bs : List FB) (ws : List FW) (js : List FJ) : List FV :=
  bs.map .body ++ (ws.map .wall ++ js.map .job)

section
variable {A : Board} {J : Jobs} {fb : A.B → FB} {fw : A.W → FW} {fj : J.V → FJ}
  {bs : List FB} {ws : List FW} {js : List FJ}

theorem mem_vertList (hb : ∀ x, x ∈ bs ↔ ∃ v, fb v = x) (hw : ∀ x, x ∈ ws ↔ ∃ v, fw v = x)
    (hj : ∀ x, x ∈ js ↔ ∃ v, fj v = x) (x : FV) :
    x ∈ vertList bs ws js ↔ ∃ v, flatV fb fw fj v = x := by
  simp only [vertList, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨b, hm, rfl⟩ | ⟨w, hm, rfl⟩ | ⟨j, hm, rfl⟩)
    · obtain ⟨v, rfl⟩ := (hb b).mp hm; exact ⟨.body v, rfl⟩
    · obtain ⟨v, rfl⟩ := (hw w).mp hm; exact ⟨.wall v, rfl⟩
    · obtain ⟨v, rfl⟩ := (hj j).mp hm; exact ⟨.job v, rfl⟩
  · rintro ⟨v | v | v, rfl⟩
    · exact .inl ⟨_, (hb _).mpr ⟨v, rfl⟩, rfl⟩
    · exact .inr (.inl ⟨_, (hw _).mpr ⟨v, rfl⟩, rfl⟩)
    · exact .inr (.inr ⟨_, (hj _).mpr ⟨v, rfl⟩, rfl⟩)

theorem nodup_vertList (hb : bs.Nodup) (hw : ws.Nodup) (hj : js.Nodup) :
    (vertList bs ws js).Nodup := by
  simp only [vertList]
  refine List.nodup_append.mpr ⟨hb.map (fun _ _ h => by injection h), List.nodup_append.mpr
    ⟨hw.map (fun _ _ h => by injection h), hj.map (fun _ _ h => by injection h), ?_⟩, ?_⟩
  · intro a ha b hb' e
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb'
    cases e
  · intro a ha b hb' e
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    rcases List.mem_append.mp hb' with h | h <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp h <;>
      cases e

theorem mem_locList {vs : List FV} (hv : ∀ x, x ∈ vs ↔ ∃ v, flatV fb fw fj v = x) (w : FLoc) :
    w ∈ locList vs ↔ ∃ v : Loc A J, flatLoc fb fw fj v = w := by
  simp only [locList, List.mem_append, List.mem_map, fixedLocs, List.mem_cons,
    List.mem_finRange, true_and, List.mem_nil_iff, or_false]
  constructor
  · rintro (⟨x, hx, rfl⟩ | h | ⟨p, rfl⟩)
    · obtain ⟨v, rfl⟩ := (hv x).mp hx
      exact ⟨.hv v, rfl⟩
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨.y, rfl⟩
      · exact ⟨.z1, rfl⟩
      · exact ⟨.z2, rfl⟩
      · exact ⟨.f1, rfl⟩
      · exact ⟨.f2, rfl⟩
      · exact ⟨.h, rfl⟩
      · exact ⟨.g, rfl⟩
      · exact ⟨.u1, rfl⟩
      · exact ⟨.u2, rfl⟩
      · exact ⟨.u4, rfl⟩
    · exact ⟨.probe p, rfl⟩
  · rintro ⟨v, rfl⟩
    rcases v with x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | p
    · exact .inl ⟨_, (hv _).mpr ⟨x, rfl⟩, rfl⟩
    all_goals simp [flatLoc]

theorem nodup_locList {vs : List FV} (h : vs.Nodup) : (locList vs).Nodup := by
  simp only [locList]
  refine List.nodup_append.mpr ⟨h.map (fun _ _ e => by injection e), List.nodup_append.mpr
    ⟨by simp [fixedLocs], (List.nodup_finRange 7).map (fun _ _ e => by injection e), ?_⟩, ?_⟩
  · intro a ha b hb e
    subst e
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    simp [fixedLocs] at ha
  · intro a ha b hb e
    subst e
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    rcases List.mem_append.mp hb with h | h
    · simp [fixedLocs] at h
    · obtain ⟨_, _, h⟩ := List.mem_map.mp h
      cases h

theorem mem_baseList {B : ℕ} {vs : List FV} (hv : ∀ x, x ∈ vs ↔ ∃ v, flatV fb fw fj v = x)
    (x : Base) : x ∈ baseList B vs ↔ ∃ v : V B A J, flatBase fb fw fj v = x := by
  obtain ⟨i, w⟩ := x
  simp only [baseList, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi, w', hw', rfl, rfl⟩
    obtain ⟨v, rfl⟩ := (mem_locList hv w').mp hw'
    exact ⟨(⟨i', hi⟩, v), rfl⟩
  · rintro ⟨⟨i', v⟩, h⟩
    simp only [flatBase, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨i'.val, i'.isLt, _, (mem_locList hv _).mpr ⟨v, rfl⟩, rfl, rfl⟩

theorem nodup_baseList (B : ℕ) {vs : List FV} (h : vs.Nodup) : (baseList B vs).Nodup := by
  rw [baseList, List.nodup_flatMap]
  refine ⟨fun i _ => (nodup_locList h).map (fun _ _ e => by injection e), ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne ?_
  intro a _ b _ ne x hx hy
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨_, _, e⟩ := List.mem_map.mp hy
  injection e with e
  exact ne e.symm

end

end Lax334601Proofs.CW7.Flat
