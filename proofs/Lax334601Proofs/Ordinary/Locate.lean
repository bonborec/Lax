import Lax334601Proofs.Ordinary.Graph
import Lax334601Proofs.CW7.Chain

/-!
Lemma locate: in a seven-label partition tree for the ordinary graph there are
nodes `X` below `Y` on one path, a block full at `X`, a block absent at `Y`, and at
least four blocks absent at `X` and full at `Y`, all strictly between the two.
-/

namespace Lax334601Proofs.CW7.Ordinary

set_option autoImplicit false

open Vertex

variable {B : ℕ} {A : Board} {J : Jobs}

/-! ## Presence of blocks -/

def Full (P : V B A J → Prop) (i : Fin B) : Prop := ∀ v, P (i, v)
def Absent (P : V B A J → Prop) (i : Fin B) : Prop := ∀ v, ¬ P (i, v)

open Classical in
noncomputable def fullSet (P : V B A J → Prop) : Finset (Fin B) :=
  Finset.univ.filter (Full P)

open Classical in
noncomputable def splitSet (P : V B A J → Prop) : Finset (Fin B) :=
  Finset.univ.filter (fun i => ¬ Full P i ∧ ¬ Absent P i)

theorem mem_fullSet {P : V B A J → Prop} {i : Fin B} : i ∈ fullSet P ↔ Full P i := by
  simp [fullSet]

theorem mem_splitSet {P : V B A J → Prop} {i : Fin B} :
    i ∈ splitSet P ↔ ¬ Full P i ∧ ¬ Absent P i := by
  simp [splitSet]

/-! ## Reading roles -/

def uOf : Role → Loc A J
  | .one => .u1
  | .two => .u2
  | .four => .u4
  | .three => .h

theorem role_uOf {r : Role} (h : r ≠ .three) : (uOf r : Loc A J).role = r := by
  cases r
  · rfl
  · rfl
  · exact absurd rfl h
  · rfl

theorem front_uOf (r : Role) : (uOf r : Loc A J).front = false := by cases r <;> rfl

theorem reads_three (v : Loc A J) : v.reads .three = false := by
  rcases v with z | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | p
  · change readsOf (Vertex.output z) .three = false
    generalize Vertex.output z = c
    revert c; decide
  all_goals rfl

/-- An edge from an earlier block to a later vertex is given by what the later one reads,
except for a front meeting the next clock. -/
theorem adj_earlier {i j : Fin B} (h : i < j) {v w : Loc A J} (hf : v.front = false) :
    adj ((i, v) : V B A J) (j, w) ↔ w.reads v.role = true := by
  rw [adj_lt h]
  simp [later, hf]

theorem adj_later {i j : Fin B} (h : i < j) {v w : Loc A J} (hf : v.front = false) :
    adj ((j, w) : V B A J) (i, v) ↔ w.reads v.role = true := by
  rw [adj_gt h]
  simp [later, hf]

/-- An edge from an earlier block to a later vertex that is not a clock. -/
theorem adj_earlier' {i j : Fin B} (h : i < j) {v w : Loc A J} (hc : w.clock = false) :
    adj ((i, v) : V B A J) (j, w) ↔ w.reads v.role = true := by
  rw [adj_lt h]
  simp [later, hc]

theorem adj_later' {i j : Fin B} (h : i < j) {v w : Loc A J} (hc : w.clock = false) :
    adj ((j, w) : V B A J) (i, v) ↔ w.reads v.role = true := by
  rw [adj_gt h]
  simp [later, hc]

theorem probe_isolated {i : Fin B} {p : Fin 7} {w : Loc A J} :
    ¬ adj ((i, .probe p) : V B A J) (i, w) := by
  rw [adj_same]
  rcases w with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp [Loc.inside, Loc.cyc, Loc.ticks]

theorem probe_isolated' {i : Fin B} {p : Fin 7} {w : Loc A J} :
    ¬ adj ((i, w) : V B A J) (i, .probe p) := by
  rw [adj_same]
  rcases w with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp [Loc.inside, Loc.cyc, Loc.ticks]

/-! ## A full block has no absent earlier block -/

def rd (a : Fin 8) (r : Role) : Bool := if h : a.val < 7 then probeReads ⟨a.val, h⟩ r else false

theorem rd_dist : ∀ a b : Fin 8, a ≠ b → ∃ r : Role, r ≠ .three ∧ rd a r ≠ rd b r := by
  decide

theorem rd_dist' {a b : Fin 8} (h : a ≠ b) :
    ∃ r : Role, r ≠ .three ∧ rd a r ≠ rd b r := rd_dist a b h

def eight (a : Fin 8) : Loc A J := if h : a.val < 7 then .probe ⟨a.val, h⟩ else .h

theorem eight_reads (a : Fin 8) (r : Role) : (eight a : Loc A J).reads r = rd a r := by
  unfold eight rd
  split_ifs with h
  · cases r <;> rfl
  · cases r <;> rfl

theorem no_earlier_absent {P : V B A J → Prop} {l : V B A J → Label}
    (hp : Persist adj P l) {i j : Fin B} (hj : Full P j) (hi : Absent P i) (h : i < j) : False := by
  have inj : Function.Injective (fun a : Fin 8 => l (j, eight a)) := by
    intro a b eq
    by_contra ne
    obtain ⟨r, hr, d⟩ := rd_dist' ne
    have ea := adj_later (A := A) (J := J) h (v := uOf r) (w := eight a) (front_uOf r)
    have eb := adj_later (A := A) (J := J) h (v := uOf r) (w := eight b) (front_uOf r)
    rw [role_uOf hr, eight_reads] at ea eb
    cases ha : rd a r <;> cases hb : rd b r <;> rw [ha, hb] at d
    · exact d rfl
    · exact hp.ne (hj _) (hj _) (hi _) (eb.mpr hb) (fun e => by simp [ea.mp e] at ha) eq.symm
    · exact hp.ne (hj _) (hj _) (hi _) (ea.mpr ha) (fun e => by simp [eb.mp e] at hb) eq
    · exact d rfl
  have := Fintype.card_le_of_injective _ inj
  simp at this

/-! ## At most 56 split blocks -/

abbrev Kind := (Fin 3 × Bool) ⊕ Bool

def rl : Fin 3 → Role
  | ⟨0, _⟩ => .one
  | ⟨1, _⟩ => .two
  | _ => .four

theorem rl_ne (a : Fin 3) : rl a ≠ .three := by revert a; decide

/-- A pair in a split block on opposite sides of the node, of one of eight kinds. -/
def Wit (P : V B A J → Prop) (i : Fin B) : Kind → V B A J → V B A J → Prop
  | .inl (a, true), x, y => P x ∧ ¬ P y ∧ (∃ p, x = (i, .probe p) ∧ probeReads p (rl a) = true) ∧
      y.1 = i ∧ y.2.role = rl a
  | .inl (a, false), x, y => P x ∧ ¬ P y ∧ (∃ p, y = (i, .probe p) ∧ probeReads p (rl a) = true) ∧
      x.1 = i ∧ x.2.role = rl a
  | .inr true, x, y => P x ∧ ¬ P y ∧ x.1 = i ∧ y.1 = i ∧ (∀ r, x.2.reads r = false) ∧ adj x y
  | .inr false, x, y => P x ∧ ¬ P y ∧ x.1 = i ∧ y.1 = i ∧ y.2.role = .three ∧ adj x y

theorem Wit.inside {P : V B A J → Prop} {i : Fin B} {κ : Kind} {x y : V B A J}
    (w : Wit P i κ x y) : P x ∧ x.1 = i := by
  rcases κ with ⟨a, _ | _⟩ | _ | _
  · exact ⟨w.1, w.2.2.2.1⟩
  · obtain ⟨p, rfl, _⟩ := w.2.2.1; exact ⟨w.1, rfl⟩
  · exact ⟨w.1, w.2.2.1⟩
  · exact ⟨w.1, w.2.2.1⟩

/-- Witnesses of one kind in two blocks are distinguished by a vertex outside. -/
theorem Wit.dist {P : V B A J → Prop} {i i' : Fin B} (h : i < i') {κ : Kind} {x y x' y' : V B A J}
    (w : Wit P i κ x y) (w' : Wit P i' κ x' y') :
    ∃ z, ¬ P z ∧ ¬ (adj x z ↔ adj x' z) := by
  rcases κ with ⟨a, _ | _⟩ | _ | _
  · -- the inside endpoint has the role read by the later probe
    obtain ⟨_, _, _, hx1, hx2⟩ := w
    obtain ⟨_, ny', ⟨p', hy', rp'⟩, hx1', _⟩ := w'
    refine ⟨y', ny', fun iff => ?_⟩
    subst hy'
    obtain ⟨xi, xv⟩ := x
    obtain ⟨xi', xv'⟩ := x'
    change xi = i at hx1
    change xv.role = rl a at hx2
    change xi' = i' at hx1'
    subst hx1 hx1'
    have e1 : adj ((xi, xv) : V B A J) (xi', .probe p') :=
      (adj_earlier' h rfl).mpr (by rw [hx2]; exact rp')
    exact probe_isolated' (iff.mp e1)
  · -- the outside endpoint is seen by the later probe
    obtain ⟨_, ny, ⟨p, hx, _⟩, hy1, hy2⟩ := w
    obtain ⟨_, _, ⟨p', hx', rp'⟩, _, _⟩ := w'
    subst hx hx'
    obtain ⟨yi, yv⟩ := y
    change yi = i at hy1
    change yv.role = rl a at hy2
    subst hy1
    refine ⟨(yi, yv), ny, fun iff => ?_⟩
    have e2 : adj ((i', .probe p') : V B A J) (yi, yv) := by
      rw [adj_later' h rfl]
      change probeReads p' yv.role = true
      rw [hy2]; exact rp'
    exact probe_isolated (iff.mpr e2)
  · -- nobody reads role 3
    obtain ⟨_, ny, _, hy1, hr, e⟩ := w
    obtain ⟨_, _, hx1', _, _, _⟩ := w'
    refine ⟨y, ny, fun iff => ?_⟩
    obtain ⟨yi, yv⟩ := y
    obtain ⟨xi', xv'⟩ := x'
    change yi = i at hy1
    change xi' = i' at hx1'
    change yv.role = .three at hr
    subst hy1 hx1'
    have e' := iff.mp e
    rw [adj_gt h] at e'
    have := e'.1
    change xv'.reads yv.role = true at this
    rw [hr, reads_three] at this
    exact Bool.false_ne_true this
  · -- a silent vertex reads nothing
    obtain ⟨_, ny, _, hy1, _, e⟩ := w
    obtain ⟨_, _, hx1', _, sil', _⟩ := w'
    refine ⟨y, ny, fun iff => ?_⟩
    obtain ⟨yi, yv⟩ := y
    obtain ⟨xi', xv'⟩ := x'
    change yi = i at hy1
    change xi' = i' at hx1'
    subst hy1 hx1'
    have e' := iff.mp e
    rw [adj_gt h] at e'
    have := e'.1
    rw [sil'] at this
    exact Bool.false_ne_true this

/-- Every vertex of a block is a probe, has role 1, 2 or 4, or is a silent vertex of role 3
with a neighbor of role 1 or 2 in its block. -/
theorem loc_cases (cnbr : ∀ v, J.col v = none → ∃ w, J.edge v w ∧ J.col w ≠ none)
    (v : Loc A J) :
    (∃ p, v = .probe p) ∨ (∃ a, v.role = rl a) ∨
    (v.role = .three ∧ (∀ r, v.reads r = false) ∧
      ∃ w : Loc A J, (∃ a : Fin 2, w.role = rl a.castSucc) ∧ Loc.inside v w) := by
  rcases v with (x | u | j0) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | p
  · -- a body vertex has role 1 or 2
    right; left
    change ∃ a, roleOf (Vertex.output (.body x)) = rl a
    change ∃ a, roleOf (if A.aux x then auxPaint (A.hue x) else paint (A.hue x)) = rl a
    cases A.aux x <;> cases A.hue x
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · exact .inr (.inl ⟨2, rfl⟩)
  · cases hc : J.col j0 with
    | some b =>
      right; left
      change ∃ a, roleOf ((J.col j0).elim 5 paint) = rl a
      rw [hc]
      cases b
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    | none =>
      right; right
      obtain ⟨w, e, hw⟩ := cnbr j0 hc
      refine ⟨by change roleOf ((J.col j0).elim 5 paint) = .three; rw [hc]; rfl, ?_,
        .hv (.job w), ?_, ?_⟩
      · intro r
        change readsOf ((J.col j0).elim 5 paint) r = false
        rw [hc]; cases r <;> rfl
      · change ∃ a : Fin 2, roleOf ((J.col w).elim 5 paint) = rl a.castSucc
        rcases hb : J.col w with _ | b
        · exact (hw hb).elim
        · cases b
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
      · change Vertex.adj (A := A) (.job j0) (.job w)
        exact e
  all_goals first
    | exact .inr (.inl ⟨0, rfl⟩)
    | exact .inr (.inl ⟨1, rfl⟩)
    | exact .inr (.inl ⟨2, rfl⟩)
    | exact .inl ⟨_, rfl⟩
    | exact .inr (.inr ⟨rfl, fun r => by cases r <;> rfl, .g, ⟨1, rfl⟩, rfl⟩)

theorem probeReads_six (r : Role) (h : r ≠ .three) : probeReads 6 r = true := by
  cases r <;> first | rfl | exact (h rfl).elim

theorem probe_reads_some (p : Fin 7) : ∃ a : Fin 3, probeReads p (rl a) = true := by
  revert p; decide

theorem inside_symm' (sA : A.Symm) (sJ : J.Symm) {v w : Loc A J} (h : Loc.inside v w) :
    Loc.inside w v := Loc.inside_symm sA sJ h

/-- Every split block has a witness. -/
theorem wit_exists (sA : A.Symm) (sJ : J.Symm)
    (cnbr : ∀ v, J.col v = none → ∃ w, J.edge v w ∧ J.col w ≠ none)
    {P : V B A J → Prop} {i : Fin B} (hf : ¬ Full P i) (ha : ¬ Absent P i) :
    ∃ κ x y, Wit P i κ x y := by
  have out : ∃ v, ¬ P (i, v) := by
    by_contra n; push Not at n; exact hf n
  have inn : ∃ v, P (i, v) := by
    by_contra n; push Not at n; exact ha n
  by_cases h6 : P (i, .probe 6)
  · by_cases hu : ∃ v : Loc A J, ¬ P (i, v) ∧ ∃ a, v.role = rl a
    · obtain ⟨v, hv, a, hr⟩ := hu
      exact ⟨.inl (a, true), (i, .probe 6), (i, v), h6, hv,
        ⟨6, rfl, probeReads_six _ (rl_ne a)⟩, rfl, hr⟩
    push Not at hu
    by_cases hp : ∃ p, ¬ P (i, .probe p)
    · obtain ⟨p, hp⟩ := hp
      obtain ⟨a, ra⟩ := probe_reads_some p
      refine ⟨.inl (a, false), (i, uOf (rl a)), (i, .probe p), ?_, hp, ⟨p, rfl, ra⟩, rfl,
        role_uOf (rl_ne a)⟩
      by_contra n
      exact hu _ n a (role_uOf (rl_ne a))
    push Not at hp
    obtain ⟨v, hv⟩ := out
    rcases loc_cases cnbr v with ⟨p, rfl⟩ | ⟨a, hr⟩ | ⟨hr, _, w, ⟨a, hw⟩, e⟩
    · exact (hv (hp p)).elim
    · exact (hu v hv a hr).elim
    · refine ⟨.inr false, (i, w), (i, v), ?_, hv, rfl, rfl, hr,
        adj_same.mpr (inside_symm' sA sJ e)⟩
      by_contra n
      exact hu w n a.castSucc hw
  · by_cases hu : ∃ v : Loc A J, P (i, v) ∧ ∃ a, v.role = rl a
    · obtain ⟨v, hv, a, hr⟩ := hu
      exact ⟨.inl (a, false), (i, v), (i, .probe 6), hv, h6,
        ⟨6, rfl, probeReads_six _ (rl_ne a)⟩, rfl, hr⟩
    push Not at hu
    by_cases hp : ∃ p, P (i, .probe p)
    · obtain ⟨p, hp⟩ := hp
      obtain ⟨a, ra⟩ := probe_reads_some p
      refine ⟨.inl (a, true), (i, .probe p), (i, uOf (rl a)), hp, ?_, ⟨p, rfl, ra⟩, rfl,
        role_uOf (rl_ne a)⟩
      exact fun n => hu _ n a (role_uOf (rl_ne a))
    push Not at hp
    obtain ⟨v, hv⟩ := inn
    rcases loc_cases cnbr v with ⟨p, rfl⟩ | ⟨a, hr⟩ | ⟨_, sil, w, ⟨a, hw⟩, e⟩
    · exact (hp p hv).elim
    · exact (hu v hv a hr).elim
    · exact ⟨.inr true, (i, v), (i, w), hv, fun n => hu w n a.castSucc hw, rfl, rfl, sil,
        adj_same.mpr e⟩

theorem split_card (sA : A.Symm) (sJ : J.Symm)
    (cnbr : ∀ v, J.col v = none → ∃ w, J.edge v w ∧ J.col w ≠ none)
    {P : V B A J → Prop} {l : V B A J → Label} (hp : Persist adj P l) :
    (splitSet P).card ≤ 56 := by
  have ex : ∀ i : Fin B, ∃ (κ : Kind) (x y : V B A J), i ∈ splitSet P → Wit P i κ x y := by
    intro i
    by_cases hi : i ∈ splitSet P
    · rw [mem_splitSet] at hi
      obtain ⟨κ, x, y, w⟩ := wit_exists sA sJ cnbr hi.1 hi.2
      exact ⟨κ, x, y, fun _ => w⟩
    · exact ⟨.inr true, (i, .y), (i, .y), fun h => (hi h).elim⟩
  choose κ x y hw using ex
  have inj : Set.InjOn (fun i => (κ i, l (x i))) (splitSet P) := by
    intro i hi i' hi' eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨ek, el⟩ := eq
    by_contra ne
    have w := hw i hi
    have w' := hw i' hi'
    rw [ek] at w
    rcases lt_or_gt_of_ne ne with h | h
    · obtain ⟨z, hz, d⟩ := w.dist h w'
      by_cases e : adj (x i) z
      · exact hp.ne w.inside.1 w'.inside.1 hz e (fun e' => d ⟨fun _ => e', fun _ => e⟩) el
      · exact hp.ne w'.inside.1 w.inside.1 hz (by by_contra e'; exact d ⟨fun e'' => (e e'').elim,
          fun e'' => (e' e'').elim⟩) e el.symm
    · obtain ⟨z, hz, d⟩ := w'.dist h w
      by_cases e : adj (x i') z
      · exact hp.ne w'.inside.1 w.inside.1 hz e (fun e' => d ⟨fun _ => e', fun _ => e⟩) el.symm
      · exact hp.ne w.inside.1 w'.inside.1 hz (by by_contra e'; exact d ⟨fun e'' => (e e'').elim,
          fun e'' => (e' e'').elim⟩) e el
  have := Finset.card_le_card_of_injOn _ (fun i _ => Finset.mem_univ _) inj
  simpa using this

/-! ## Unions -/

section Union
variable {P : V B A J → Prop} {s : V B A J → Bool}

/-- A block full at a union is full in one operand or split in the first. -/
theorem full_sub {i : Fin B} (h : Full P i) :
    Full (fun x => P x ∧ s x = false) i ∨ Full (fun x => P x ∧ s x = true) i ∨
      i ∈ splitSet (fun x => P x ∧ s x = false) := by
  by_cases f0 : Full (fun x => P x ∧ s x = false) i
  · exact .inl f0
  by_cases a0 : Absent (fun x => P x ∧ s x = false) i
  · refine .inr (.inl fun v => ⟨h v, ?_⟩)
    cases hs : s (i, v)
    · exact (a0 v ⟨h v, hs⟩).elim
    · rfl
  · exact .inr (.inr (mem_splitSet.mpr ⟨f0, a0⟩))

theorem card_full_le :
    (fullSet P).card ≤ (fullSet (fun x => P x ∧ s x = false)).card +
      (fullSet (fun x => P x ∧ s x = true)).card +
      (splitSet (fun x => P x ∧ s x = false)).card := by
  have sub : fullSet P ⊆ fullSet (fun x => P x ∧ s x = false) ∪
      fullSet (fun x => P x ∧ s x = true) ∪ splitSet (fun x => P x ∧ s x = false) := by
    intro i hi
    rw [mem_fullSet] at hi
    rcases full_sub (s := s) hi with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_fullSet.mpr h))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_fullSet.mpr h))
    · exact Finset.mem_union_right _ h
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (by
      have := Finset.card_union_le (fullSet (fun x => P x ∧ s x = false))
        (fullSet (fun x => P x ∧ s x = true))
      omega))

/-- At most one operand of a union has a full block. -/
theorem one_side {l : V B A J → Label} (h0 : Persist adj (fun x => P x ∧ s x = false) l)
    (h1 : Persist adj (fun x => P x ∧ s x = true) l) :
    (fullSet (fun x => P x ∧ s x = false)).card = 0 ∨
      (fullSet (fun x => P x ∧ s x = true)).card = 0 := by
  by_contra n
  push Not at n
  obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero n.1)
  obtain ⟨i1, hi1⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero n.2)
  rw [mem_fullSet] at hi0 hi1
  have a1 : Absent (fun x => P x ∧ s x = false) i1 := fun v hv => by
    have h1 := (hi1 v).2; rw [hv.2] at h1; cases h1
  have a0 : Absent (fun x => P x ∧ s x = true) i0 := fun v hv => by
    have h1 := (hi0 v).2; rw [hv.2] at h1; cases h1
  rcases lt_trichotomy i0 i1 with h | rfl | h
  · exact no_earlier_absent h1 hi1 a0 h
  · exact a1 .y (hi0 .y)
  · exact no_earlier_absent h0 hi0 a1 h

end Union

theorem fullSet_top : fullSet (fun _ : V B A J => True) = Finset.univ := by
  ext i; simp [mem_fullSet, Full]

theorem not_leaf {n : ℕ} (hn : 0 < n) (P : V B A J → Prop) (h : ∀ ⦃x y⦄, P x → P y → x = y) :
    ¬ n ≤ (fullSet P).card := by
  intro g
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (fullSet P).card)
  rw [mem_fullSet] at hi
  have := h (hi .u1) (hi .u2)
  simp at this

theorem absent_of {P : V B A J → Prop} {i : Fin B} (hf : ¬ Full P i)
    (hs : i ∉ splitSet P) : Absent P i := by
  rw [mem_splitSet] at hs
  by_contra n
  exact hs ⟨hf, n⟩

/-- **Lemma locate.** -/
theorem locate (sA : A.Symm) (sJ : J.Symm)
    (cnbr : ∀ v, J.col v = none → ∃ w, J.edge v w ∧ J.col w ≠ none)
    (hB : 228 ≤ B) {l : V B A J → Label} (t : Tree adj (fun _ => True) l) :
    ∃ (c : Chain (adj (B := B) (A := A) (J := J)) Label) (I K : Fin B),
      Full (c.P 0) I ∧ Absent (c.P c.m) K ∧ ∃ S : Finset (Fin B), 4 ≤ S.card ∧
        ∀ s ∈ S, Absent (c.P 0) s ∧ Full (c.P c.m) s ∧ I < s ∧ s < K := by
  obtain ⟨c1, -, -, gY, s1, ns1, ps1, tY⟩ :=
    descend (E := adj (B := B) (A := A) (J := J)) (fun P => 116 ≤ (fullSet P).card)
      (not_leaf (by omega)) t Persist.top
      (by rw [fullSet_top, Finset.card_univ, Fintype.card_fin]; omega)
  -- a block absent at `Y`
  have bY : (fullSet (c1.P 0)).card ≤ 171 := by
    have := card_full_le (P := c1.P 0) (s := s1)
    have h0 := ns1 false
    have h1 := ns1 true
    have sp := split_card sA sJ cnbr (ps1 false)
    rcases one_side (ps1 false) (ps1 true) with e | e <;> simp only [not_le] at h0 h1 <;> omega
  have tY' : (fullSet (c1.P 0) ∪ splitSet (c1.P 0)).card < (Finset.univ : Finset (Fin B)).card := by
    have := Finset.card_union_le (fullSet (c1.P 0)) (splitSet (c1.P 0))
    have := split_card sA sJ cnbr (c1.persist 0 (Nat.zero_le _))
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨K, -, hK⟩ := Finset.exists_mem_notMem_of_card_lt_card tY'
  rw [Finset.mem_union, not_or, mem_fullSet] at hK
  have aK : Absent (c1.P 0) K := absent_of hK.1 hK.2
  -- descend to the first node with a full block
  obtain ⟨c, cP, -, gX, s2, ns2, ps2, -⟩ :=
    descend (E := adj (B := B) (A := A) (J := J)) (fun P => 1 ≤ (fullSet P).card)
      (not_leaf (by omega)) tY (c1.persist 0 (Nat.zero_le _)) (by omega)
  have fX : (fullSet (c.P 0)).card ≤ 56 := by
    have := card_full_le (P := c.P 0) (s := s2)
    have h0 := ns2 false
    have h1 := ns2 true
    have sp := split_card sA sJ cnbr (ps2 false)
    simp only [not_le, Nat.lt_one_iff] at h0 h1
    omega
  have sX := split_card sA sJ cnbr (c.persist 0 (Nat.zero_le _))
  obtain ⟨I, hI⟩ := Finset.card_pos.mp (by omega : 0 < (fullSet (c.P 0)).card)
  rw [mem_fullSet] at hI
  refine ⟨c, I, K, hI, by rw [cP]; exact aK, fullSet (c1.P 0) \ (fullSet (c.P 0) ∪ splitSet (c.P 0)),
    ?_, ?_⟩
  · have := Finset.le_card_sdiff (fullSet (c.P 0) ∪ splitSet (c.P 0)) (fullSet (c1.P 0))
    have := Finset.card_union_le (fullSet (c.P 0)) (splitSet (c.P 0))
    omega
  · intro s hs
    rw [Finset.mem_sdiff, Finset.mem_union, not_or, mem_fullSet, mem_fullSet] at hs
    obtain ⟨fY, nf, ns⟩ := hs
    have aX : Absent (c.P 0) s := absent_of nf ns
    have fY' : Full (c.P c.m) s := by rw [cP]; exact fY
    refine ⟨aX, fY', ?_, ?_⟩
    · rcases lt_trichotomy I s with h | rfl | h
      · exact h
      · exact (aX .y (hI .y)).elim
      · exact (no_earlier_absent (c.persist 0 (Nat.zero_le _)) hI aX h).elim
    · rcases lt_trichotomy s K with h | rfl | h
      · exact h
      · exact (aK .y (fY .y)).elim
      · exact (no_earlier_absent (c1.persist 0 (Nat.zero_le _)) fY aK h).elim

end Lax334601Proofs.CW7.Ordinary
