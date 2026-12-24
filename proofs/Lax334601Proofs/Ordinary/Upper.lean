import Lax334601Proofs.Ordinary.Graph

/-! Lemma upper: a seven-label construction of the ordinary graph from one of
the prescribed graph, block by block. Before block `k` all earlier vertices are
on the four base labels of their roles, except the fronts of block `k - 1`. -/

namespace Lax334601Proofs.CW7.Ordinary
set_option autoImplicit false
open Vertex

variable {B : ℕ} {A : Board} {J : Jobs}

def base : Role → Label
  | .one => 0 | .two => 1 | .three => 2 | .four => 3

def frontLab : Loc A J → Label
  | .f1 | .f2 => 4
  | .g => 5
  | v => base v.role

/-- The labels after the blocks before `k`. -/
def lam (k : ℕ) (x : V B A J) : Label :=
  if x.1.val + 1 = k then frontLab x.2 else base x.2.role

theorem base_lt (r : Role) : (base r).val < 4 := by cases r <;> decide

theorem base_inj {r s : Role} (h : base r = base s) : r = s := by
  cases r <;> cases s <;> first | rfl | exact absurd h (by decide)

theorem frontLab_cases (v : Loc A J) :
    (frontLab v = base v.role ∧ v.front = false) ∨
    ((v = .f1 ∨ v = .f2) ∧ frontLab v = 4) ∨ (v = .g ∧ frontLab v = 5) := by
  cases v <;> simp [frontLab, Loc.front]

theorem lam_cases (k : ℕ) (x : V B A J) :
    (lam k x = base x.2.role ∧ ¬ (x.1.val + 1 = k ∧ x.2.front = true)) ∨
    (x.1.val + 1 = k ∧ (x.2 = .f1 ∨ x.2 = .f2) ∧ lam k x = 4) ∨
    (x.1.val + 1 = k ∧ x.2 = .g ∧ lam k x = 5) := by
  unfold lam
  split_ifs with h
  · rcases frontLab_cases x.2 with ⟨e, f⟩ | ⟨e, f⟩ | ⟨e, f⟩
    · exact .inl ⟨e, by simp [f]⟩
    · exact .inr (.inl ⟨h, e, f⟩)
    · exact .inr (.inr ⟨h, e, f⟩)
  · exact .inl ⟨rfl, fun c => h c.1⟩

/-- The role is determined by the label. -/
def roleOfLab (c : Label) : Role :=
  match c.val with
  | 0 | 4 => .one | 1 | 5 => .two | 2 => .three | _ => .four

theorem roleOfLab_base (r : Role) : roleOfLab (base r) = r := by cases r <;> rfl

theorem role_lam (k : ℕ) (x : V B A J) : roleOfLab (lam k x) = x.2.role := by
  rcases lam_cases k x with ⟨e, _⟩ | ⟨_, h | h, e⟩ | ⟨_, e, f⟩
  · rw [e, roleOfLab_base]
  · rw [e, h]; rfl
  · rw [e, h]; rfl
  · rw [f, e]; rfl

theorem lam_ne_six (k : ℕ) (x : V B A J) : lam k x ≠ 6 := by
  rcases lam_cases k x with ⟨e, _⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e]
  · have := base_lt x.2.role; intro h; rw [h] at this; exact absurd this (by decide)
  all_goals decide

theorem lam_three {k : ℕ} {x : V B A J} : lam k x = 3 ↔ x.2.role = .four := by
  rcases lam_cases k x with ⟨e, f⟩ | ⟨_, h, e⟩ | ⟨_, h, e⟩ <;> rw [e]
  · constructor
    · intro h; exact base_inj (h.trans (rfl : (3 : Label) = base .four))
    · intro h; rw [h]; rfl
  · rcases h with h | h <;> rw [h] <;> simp [Loc.role]
  · rw [h]; simp [Loc.role]

theorem lam_two {k : ℕ} {x : V B A J} : lam k x = 2 ↔ x.2.role = .three := by
  rcases lam_cases k x with ⟨e, f⟩ | ⟨_, h, e⟩ | ⟨_, h, e⟩ <;> rw [e]
  · constructor
    · intro h; exact base_inj (h.trans (rfl : (2 : Label) = base .three))
    · intro h; rw [h]; rfl
  · rcases h with h | h <;> rw [h] <;> simp [Loc.role]
  · rw [h]; simp [Loc.role]

theorem lam_low {k : ℕ} {x : V B A J} (r : Role) (hr : r = .one ∨ r = .two) :
    lam k x = base r ↔ x.2.role = r ∧ ¬ (x.1.val + 1 = k ∧ x.2.front = true) := by
  rcases lam_cases k x with ⟨e, f⟩ | ⟨g1, h, e⟩ | ⟨g1, h, e⟩ <;> rw [e]
  · exact ⟨fun h => ⟨base_inj h, f⟩, fun ⟨h, _⟩ => by rw [h]⟩
  · have : ¬ (4 : Label) = base r := by rcases hr with rfl | rfl <;> decide
    exact ⟨fun h => absurd h this,
      fun ⟨_, h2⟩ => absurd ⟨g1, by rcases h with h | h <;> rw [h] <;> rfl⟩ h2⟩
  · have : ¬ (5 : Label) = base r := by rcases hr with rfl | rfl <;> decide
    exact ⟨fun h => absurd h this, fun ⟨_, h2⟩ => absurd ⟨g1, by rw [h]; rfl⟩ h2⟩

theorem lam_four {k : ℕ} {x : V B A J} :
    lam k x = 4 ↔ x.1.val + 1 = k ∧ (x.2 = .f1 ∨ x.2 = .f2) := by
  rcases lam_cases k x with ⟨e, f⟩ | ⟨g1, h, e⟩ | ⟨g1, h, e⟩ <;> rw [e]
  · constructor
    · intro h; have := base_lt x.2.role; rw [h] at this; exact absurd this (by decide)
    · rintro ⟨h1, h2⟩; exact absurd ⟨h1, by rcases h2 with h2 | h2 <;> rw [h2] <;> rfl⟩ f
  · exact ⟨fun _ => ⟨g1, h⟩, fun _ => rfl⟩
  · constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨_, h2 | h2⟩ <;> rw [h] at h2 <;> cases h2

theorem lam_five {k : ℕ} {x : V B A J} : lam k x = 5 ↔ x.1.val + 1 = k ∧ x.2 = .g := by
  rcases lam_cases k x with ⟨e, f⟩ | ⟨g1, h, e⟩ | ⟨g1, h, e⟩ <;> rw [e]
  · constructor
    · intro h; have := base_lt x.2.role; rw [h] at this; exact absurd this (by decide)
    · rintro ⟨h1, h2⟩; exact absurd ⟨h1, by rw [h2]; rfl⟩ f
  · constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨_, h2⟩; rcases h with h | h <;> rw [h] at h2 <;> cases h2
  · exact ⟨fun _ => ⟨g1, h⟩, fun _ => rfl⟩

/-! ## Adjacency to the current block -/

theorem adj_old {k : Fin B} {x : V B A J} (hx : x.1 < k) {w : Loc A J} :
    adj x (k, w) ↔ w.reads x.2.role = true ∧ ¬ (k.val = x.1.val + 1 ∧ x.2.front = true ∧ w.clock = true) := by
  obtain ⟨i, v⟩ := x
  exact adj_lt hx

theorem role_four {v : Loc A J} (h : v.role = .four) : v = .u4 ∨ ∃ w, v = .hv (.wall w) := by
  rcases v with (x | w | j) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · exfalso
    revert h
    change roleOf (if A.aux x then auxPaint (A.hue x) else paint (A.hue x)) = .four → False
    cases A.aux x <;> cases A.hue x <;> decide
  · exact .inr ⟨w, rfl⟩
  · exfalso
    revert h
    change roleOf ((J.col j).elim 5 paint) = .four → False
    rcases J.col j with _ | (_ | _) <;> decide
  all_goals first | exact .inl rfl | exact absurd h (by simp [Loc.role])

theorem four_not_front {v : Loc A J} (h : v.role = .four) : v.front = false := by
  rcases role_four h with rfl | ⟨w, rfl⟩ <;> rfl

/-- Earlier vertices of role four see the fronts of the preceding block. -/
theorem four_sees_front {k : Fin B} {a b : V B A J} (ha : a.1 < k)
    (hr : a.2.role = .four) (hb : b.1.val + 1 = k.val) (hf : b.2 = .f1 ∨ b.2 = .f2 ∨ b.2 = .g) :
    adj a b := by
  obtain ⟨i, v⟩ := a
  obtain ⟨j, w⟩ := b
  change i < k at ha
  change v.role = .four at hr
  change j.val + 1 = k.val at hb
  change w = .f1 ∨ w = .f2 ∨ w = .g at hf
  rcases lt_or_eq_of_le (show i ≤ j by rw [Fin.lt_def] at ha; rw [Fin.le_def]; omega) with c | rfl
  · rw [adj_lt c]
    refine ⟨by rw [hr]; rcases hf with rfl | rfl | rfl <;> rfl, fun h => ?_⟩
    rw [four_not_front hr] at h
    exact Bool.false_ne_true h.2.1
  · rw [adj_same]
    rcases role_four hr with rfl | ⟨u, rfl⟩ <;> rcases hf with rfl | rfl | rfl <;> rfl

/-! ## Probes -/

def lab1 (k : Fin B) (m : ℕ) (x : V B A J) : Label :=
  if x.1 < k then lam k.val x else match x.2 with
    | .probe p => if p.val < m then 2 else 6
    | _ => 0

def pres1 (k : Fin B) (m : ℕ) (x : V B A J) : Prop :=
  x.1 < k ∨ (x.1 = k ∧ ∃ p : Fin 7, x.2 = .probe p ∧ p.val < m)

theorem stage1 (sA : A.Symm) (sJ : J.Symm) {k : Fin B}
    (t : Tree (adj (B := B) (A := A) (J := J)) (fun x => x.1 < k) (lam k.val)) :
    ∀ m ≤ 7, Tree (adj (B := B) (A := A) (J := J)) (pres1 k m) (lab1 k m)
  | 0, _ => t.congr (fun x => by simp [pres1]) (fun x hx => by
      have : x.1 < k := by simpa [pres1] using hx
      simp [lab1, this])
  | m + 1, hm => by
    have sym := fun x y (e : adj x y) => adj_symm (B := B) sA sJ e
    have ih := stage1 sA sJ t m (by omega)
    let v : V B A J := (k, .probe ⟨m, by omega⟩)
    have lv : lab1 k m v = 6 := by simp [lab1, v]
    have probe_old {x : V B A J} (hx : pres1 k m x) (e : adj x v) : x.1 < k := by
      rcases hx with hx | ⟨hk, p, hp, _⟩
      · exact hx
      · obtain ⟨i, w⟩ := x
        change i = k at hk
        change w = _ at hp
        subst hk hp
        exact absurd (adj_same.mp e) (by simp [Loc.inside, Loc.cyc])
    have t2 := Tree.add sym ih v (by
        rintro (h | ⟨_, p, hp, hpm⟩)
        · exact lt_irrefl _ h
        · simp only [v, Loc.probe.injEq] at hp
          rw [← hp] at hpm
          exact lt_irrefl _ hpm)
      (fun x hx => by
        rw [lv]
        rcases hx with hx | ⟨hk, p, hp, hpm⟩
        · simp only [lab1, hx, if_true]
          exact lam_ne_six _ _
        · simp only [lab1, hk, lt_irrefl, if_false, hp, hpm, if_true]
          decide)
      (by
        intro x hx e u hu eu
        have xo := probe_old hx e
        rw [adj_old xo] at e
        rcases hu with uo | ⟨hk, p, hp, hpm⟩
        · rw [adj_old uo]
          simp only [lab1, uo, xo, if_true] at eu
          have := congrArg roleOfLab eu
          rw [role_lam, role_lam] at this
          rw [this]
          exact ⟨e.1, fun h => by simp [Loc.clock] at h⟩
        · exfalso
          simp only [lab1, xo, if_true, hk, lt_irrefl, if_false, hp, hpm] at eu
          have := lam_two.mp eu.symm
          rw [this] at e
          simp [Loc.reads, probeReads] at e)
    refine (t2.map (lab1 k (m + 1)) ?_).congr ?_ (fun _ _ => rfl)
    · have k1 (x : V B A J) (hx : pres1 k m x ∨ x = v) :
          lab1 k (m + 1) x = if lab1 k m x = 6 then 2 else lab1 k m x := by
        rcases hx with hx | rfl
        · rcases hx with hx | ⟨hk, p, hp, hpm⟩
          · simp only [lab1, hx, if_true, lam_ne_six, if_false]
          · simp only [lab1, hk, lt_irrefl, if_false, hp, hpm, if_true,
              show p.val < m + 1 by omega]
            decide
        · simp [lab1, v]
      intro x y hx hy e
      rw [k1 x hx, k1 y hy, e]
    · intro x
      constructor
      · rintro (h | ⟨hk, p, hp, hpm⟩)
        · exact .inl (.inl h)
        · by_cases hpm' : p.val < m
          · exact .inl (.inr ⟨hk, p, hp, hpm'⟩)
          · right
            obtain ⟨i, w⟩ := x
            change i = k at hk
            change w = _ at hp
            subst hk hp
            simp only [v, Prod.mk.injEq, Loc.probe.injEq, true_and]
            ext; simp; omega
      · rintro ((h | ⟨hk, p, hp, hpm⟩) | rfl)
        · exact .inl h
        · exact .inr ⟨hk, p, hp, by omega⟩
        · exact .inr ⟨rfl, _, rfl, by simp⟩

/-! ## The prescribed graph -/

def psi (c : Color) : Label :=
  match c.val with
  | 0 => 4 | 1 => 5 | 2 => 0 | 3 => 1 | 4 => 6 | _ => 2

theorem psi_ne_three (c : Color) : psi c ≠ 3 := by revert c; decide

theorem psi_eq {c : Color} {d : Label} (h : psi c = d) :
    (d = 4 ∧ c = 0) ∨ (d = 5 ∧ c = 1) ∨ (d = 0 ∧ c = 2) ∨ (d = 1 ∧ c = 3) ∨ (d = 6 ∧ c = 4) ∨
    (d = 2 ∧ c = 5) := by
  subst h; revert c; decide

theorem body_aux (h a : Bool) :
    (if a then auxPaint h else paint h) = 2 ∨ (if a then auxPaint h else paint h) = 3 → a = true := by
  revert h a; decide

theorem job_aux (c : Option Bool) : ¬ (c.elim 5 paint = 2 ∨ c.elim 5 paint = 3) := by
  revert c; decide

theorem output_aux {z : Vertex A J} (h : output z = 2 ∨ output z = 3) :
    ∃ x, z = .body x ∧ A.aux x = true := by
  rcases z with x | w | v
  · exact ⟨x, rfl, body_aux _ _ h⟩
  · have h' : (4 : Color) = 2 ∨ (4 : Color) = 3 := h
    exact absurd h' (by decide)
  · exact absurd h (job_aux _)

def lab2 (k : Fin B) (x : V B A J) : Label :=
  if x.1 < k then lam k.val x else match x.2 with
    | .probe _ => 2
    | .hv z => psi (output z)
    | _ => 0

def pres2 (k : Fin B) (x : V B A J) : Prop :=
  pres1 k 7 x ∨ (x.1 = k ∧ ∃ z, x.2 = .hv z)

theorem lab2_cases {k : Fin B} {x : V B A J} (hx : pres2 k x) :
    (x.1 < k ∧ lab2 k x = lam k.val x) ∨ (x.1 = k ∧ (∃ p, x.2 = .probe p) ∧ lab2 k x = 2) ∨
    (x.1 = k ∧ ∃ z, x.2 = .hv z ∧ lab2 k x = psi (output z)) := by
  obtain ⟨i, v⟩ := x
  rcases hx with (h | ⟨h, p, rfl, _⟩) | ⟨h, z, rfl⟩
  · exact .inl ⟨h, by simp [lab2, h]⟩
  · subst h; exact .inr (.inl ⟨rfl, ⟨p, rfl⟩, by simp [lab2]⟩)
  · subst h; exact .inr (.inr ⟨rfl, z, rfl, by simp [lab2]⟩)

theorem readsOf_cases (c : Color) (r : Role) (h : readsOf c r = true) :
    ((c.val = 0 ∨ c.val = 1) ∧ r = .four) ∨ (c.val = 4 ∧ (r = .one ∨ r = .two)) := by
  revert h; cases r <;> revert c <;> decide

/-- Pairs of labels complete to each other when the prescribed graph arrives. -/
def R2 (c d : Label) : Prop :=
  (c = 3 ∧ (d = 4 ∨ d = 5)) ∨ ((c = 0 ∨ c = 1) ∧ d = 6)

theorem stage2 (sA : A.Symm) (sJ : J.Symm) {k : Fin B}
    (hH : Feasible A J (fun _ => True))
    (t : Tree (adj (B := B) (A := A) (J := J)) (pres1 k 7) (lab1 k 7)) :
    Tree (adj (B := B) (A := A) (J := J)) (pres2 k) (lab2 k) := by
  have sym := fun x y (e : adj x y) => adj_symm (B := B) sA sJ e
  have t1 : Tree (adj (B := B) (A := A) (J := J)) (pres1 k 7) (lab2 k) :=
    t.congr (fun _ => Iff.rfl) (fun x hx => by
      rcases hx with h | ⟨h, p, hp, _⟩
      · simp [lab1, lab2, h]
      · obtain ⟨i, v⟩ := x
        change i = k at h
        change v = _ at hp
        subst h hp
        simp [lab1, lab2, p.isLt])
  let Q : V B A J → Prop := fun x => x.1 = k ∧ ∃ z, x.2 = .hv z
  let f : V B A J → Vertex A J := fun x => match x.2 with
    | .hv z => z
    | _ => .wall A.w
  have tq : Tree (adj (B := B) (A := A) (J := J)) Q (lab2 k) := by
    have t0 := (hH.recolor (w := fun z => psi (output z)) (fun x y _ _ e => congrArg psi e)).reindex
      (R := Q) (f := f) (F := adj (B := B) (A := A) (J := J))
      (by
        rintro ⟨i, v⟩ ⟨j, w⟩ ⟨hi, z, hz⟩ ⟨hj, z', hz'⟩ e
        change i = k at hi
        change j = k at hj
        change v = _ at hz
        change w = _ at hz'
        subst hi hj hz hz'
        change z = z' at e
        rw [e])
      (fun x _ => by rcases f x with _ | _ | _ <;> trivial)
      (by
        rintro ⟨i, v⟩ ⟨j, w⟩ ⟨hi, z, hz⟩ ⟨hj, z', hz'⟩
        change i = k at hi
        change j = k at hj
        change v = _ at hz
        change w = _ at hz'
        subst hi hj hz hz'
        exact adj_same)
    refine t0.congr (fun _ => Iff.rfl) ?_
    rintro ⟨i, v⟩ ⟨hi, z, hz⟩
    change i = k at hi
    change v = _ at hz
    subst hi hz
    simp [lab2, f]
  have hv_adj {z z' : Vertex A J} : adj ((k, .hv z) : V B A J) (k, .hv z') ↔ Vertex.adj z z' :=
    adj_same
  refine (Tree.glue_rel sym t1 tq ?_ (fun c d => R2 c d ∨ R2 d c) ?_ ?_ ?_).congr
    (fun _ => Iff.rfl) (fun _ _ => rfl)
  · rintro ⟨i, v⟩ (h | ⟨_, p, hp, _⟩) ⟨hi, z, hz⟩
    · exact lt_irrefl _ (hi ▸ h)
    · change v = _ at hp hz
      rw [hp] at hz
      cases hz
  · intro c d; unfold R2; revert c d; decide
  · -- crossing edges
    rintro ⟨i, v⟩ ⟨j, w⟩ hx ⟨hj, z, hz⟩ e
    change j = k at hj
    change w = _ at hz
    subst hj hz
    rcases hx with hi | ⟨hi, p, hp, _⟩
    · change i < j at hi
      rw [adj_old hi] at e
      have l1 : lab2 j (i, v) = lam j.val (i, v) := by simp [lab2, hi]
      have l2 : lab2 j ((j, .hv z) : V B A J) = psi (output z) := by simp [lab2]
      rw [l1, l2]
      left
      obtain ⟨er, ex⟩ := e
      change readsOf (output z) v.role = true at er
      generalize ho : output z = c at er
      rcases readsOf_cases c v.role er with ⟨hc, hr⟩ | ⟨hc, hr⟩
      · left
        refine ⟨lam_three.mpr hr, ?_⟩
        rcases hc with hc | hc
        · left; have : c = 0 := Fin.ext hc; rw [this]; rfl
        · right; have : c = 1 := Fin.ext hc; rw [this]; rfl
      · right
        have hc' : c = 4 := Fin.ext hc
        obtain ⟨w, rfl⟩ := output_four (ho.trans hc')
        refine ⟨?_, by rw [hc']; rfl⟩
        have nf : ¬ (((i, v) : V B A J).1.val + 1 = j.val ∧ ((i, v) : V B A J).2.front = true) :=
          fun ⟨a, b⟩ => ex ⟨a.symm, b, rfl⟩
        rcases hr with hr | hr
        · exact .inl ((lam_low .one (.inl rfl)).mpr ⟨hr, nf⟩)
        · exact .inr ((lam_low .two (.inr rfl)).mpr ⟨hr, nf⟩)
    · change i = j at hi
      change v = _ at hp
      subst hi hp
      exfalso
      rw [adj_same] at e
      rcases z with _ | _ | _ <;> simp [Loc.inside, Loc.ticks] at e
  · have comp : ∀ a b : V B A J, pres2 k a → pres2 k b → R2 (lab2 k a) (lab2 k b) → adj a b := by
      intro a b ha hb r
      rcases r with ⟨ea, eb⟩ | ⟨ea, eb⟩
      · -- role four against the red or blue class
        have ao : a.1 < k ∧ a.2.role = .four := by
          rcases lab2_cases ha with ⟨h, e⟩ | ⟨_, _, e⟩ | ⟨_, z, _, e⟩
          · exact ⟨h, lam_three.mp (e ▸ ea)⟩
          · rw [e] at ea; exact absurd ea (by decide)
          · rw [e] at ea; exact absurd ea (psi_ne_three _)
        rcases lab2_cases hb with ⟨h, e⟩ | ⟨_, _, e⟩ | ⟨hk, z, hz, e⟩
        · rw [e] at eb
          rcases eb with eb | eb
          · obtain ⟨h1, h2⟩ := lam_four.mp eb
            exact four_sees_front ao.1 ao.2 h1 (by rcases h2 with h2 | h2 <;> simp [h2])
          · obtain ⟨h1, h2⟩ := lam_five.mp eb
            exact four_sees_front ao.1 ao.2 h1 (by simp [h2])
        · rw [e] at eb; rcases eb with eb | eb <;> exact absurd eb (by decide)
        · obtain ⟨i, v⟩ := b
          change i = k at hk
          change v = _ at hz
          subst hk hz
          rw [adj_old ao.1]
          refine ⟨?_, fun h => by rw [four_not_front ao.2] at h; exact Bool.false_ne_true h.2.1⟩
          change readsOf (output z) a.2.role = true
          rw [ao.2]
          rw [e] at eb
          rcases eb with eb | eb <;> rcases psi_eq eb with ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩ <;>
            first | exact absurd h (by decide) | (rw [hc]; rfl)
      · -- the clock against the two base classes and the new classes D, E
        have bw : b.1 = k ∧ ∃ w, b.2 = .hv (.wall w) := by
          rcases lab2_cases hb with ⟨h, e⟩ | ⟨_, _, e⟩ | ⟨hk, z, hz, e⟩
          · exact absurd (e ▸ eb) (lam_ne_six _ _)
          · rw [e] at eb; exact absurd eb (by decide)
          · rw [e] at eb
            rcases psi_eq eb with ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩ <;>
              first | exact absurd h (by decide) | skip
            obtain ⟨w, rfl⟩ := output_four hc
            exact ⟨hk, w, hz⟩
        obtain ⟨hk, w, hw⟩ := bw
        obtain ⟨j, u⟩ := b
        change j = k at hk
        change u = _ at hw
        subst hk hw
        rcases lab2_cases ha with ⟨h, e⟩ | ⟨_, _, e⟩ | ⟨hk, z, hz, e⟩
        · rw [adj_old h]
          rw [e] at ea
          have nf : ∀ r : Role, (r = .one ∨ r = .two) → lam j.val a = base r →
              (Loc.hv (.wall w) : Loc A J).reads a.2.role = true ∧
              ¬ (j.val = a.1.val + 1 ∧ a.2.front = true ∧ (Loc.hv (.wall w) : Loc A J).clock = true) := by
            intro r hr er
            obtain ⟨h1, h2⟩ := (lam_low r hr).mp er
            refine ⟨?_, fun ⟨c1, c2, _⟩ => h2 ⟨c1.symm, c2⟩⟩
            change readsOf 4 a.2.role = true
            rw [h1]
            rcases hr with rfl | rfl <;> rfl
          rcases ea with ea | ea
          · exact nf .one (.inl rfl) ea
          · exact nf .two (.inr rfl) ea
        · rw [e] at ea; rcases ea with ea | ea <;> exact absurd ea (by decide)
        · obtain ⟨i, v⟩ := a
          change i = j at hk
          change v = _ at hz
          subst hk hz
          rw [hv_adj]
          rw [e] at ea
          have hd : output z = 2 ∨ output z = 3 := by
            rcases ea with ea | ea <;>
              rcases psi_eq ea with ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩ <;>
              first | exact absurd h (by decide) | exact .inl hc | exact .inr hc
          obtain ⟨x, rfl, hx⟩ := output_aux hd
          exact A.clean x hx w
    rintro a b ha hb (r | r)
    · exact comp a b ha hb r
    · exact sym _ _ (comp b a hb ha r)

/-! ## The five-cycle -/

def mB (c : Label) : Label := if c = 5 then 1 else c

def isCyc : Loc A J → Prop
  | .y | .z1 | .z2 | .f1 | .f2 => True
  | _ => False

def cycLab : Loc A J → Label
  | .y => 0
  | .z1 | .z2 => 4
  | .f1 | .f2 => 5
  | _ => 0

def lab4 (k : Fin B) (x : V B A J) : Label :=
  if x.1 < k then mB (lam k.val x) else match x.2 with
    | .probe _ => 2
    | .hv z => mB (psi (output z))
    | v => cycLab v

def pres3 (k : Fin B) (x : V B A J) : Prop := pres2 k x ∨ (x.1 = k ∧ isCyc x.2)

theorem mB_ne_five (c : Label) : mB c ≠ 5 := by revert c; decide

theorem mB_eq {c d : Label} (h : mB c = d) (hd : d ≠ 1) : c = d := by
  unfold mB at h; split_ifs at h with hc
  · exact absurd h.symm hd
  · exact h

theorem lab4_cases {k : Fin B} {x : V B A J} (hx : pres3 k x) :
    (x.1 < k ∧ lab4 k x = mB (lam k.val x)) ∨ (x.1 = k ∧ (∃ p, x.2 = .probe p) ∧ lab4 k x = 2) ∨
    (x.1 = k ∧ ∃ z, x.2 = .hv z ∧ lab4 k x = mB (psi (output z))) ∨
    (x.1 = k ∧ isCyc x.2 ∧ lab4 k x = cycLab x.2) := by
  obtain ⟨i, v⟩ := x
  rcases hx with ((h | ⟨h, p, rfl, _⟩) | ⟨h, z, rfl⟩) | ⟨h, hc⟩
  · exact .inl ⟨h, by simp [lab4, h]⟩
  · subst h; exact .inr (.inl ⟨rfl, ⟨p, rfl⟩, by simp [lab4]⟩)
  · subst h; exact .inr (.inr (.inl ⟨rfl, z, rfl, by simp [lab4]⟩))
  · change i = k at h
    subst h
    refine .inr (.inr (.inr ⟨rfl, hc, ?_⟩))
    rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      first | exact hc.elim | simp [lab4]

def R4 (c d : Label) : Prop := (c = 6 ∧ (d = 0 ∨ d = 5)) ∨ (c = 3 ∧ (d = 4 ∨ d = 5))

theorem stage3 (sA : A.Symm) (sJ : J.Symm) {k : Fin B}
    (t : Tree (adj (B := B) (A := A) (J := J)) (pres2 k) (lab2 k)) :
    Tree (adj (B := B) (A := A) (J := J)) (pres3 k) (lab4 k) := by
  have sym := fun x y (e : adj x y) => adj_symm (B := B) sA sJ e
  have t1 : Tree (adj (B := B) (A := A) (J := J)) (pres2 k) (lab4 k) := by
    refine t.map _ fun x y hx hy e => ?_
    have m (x : V B A J) (hx : pres2 k x) : lab4 k x = mB (lab2 k x) := by
      rcases lab2_cases hx with ⟨h, e⟩ | ⟨h, ⟨p, hp⟩, e⟩ | ⟨h, z, hz, e⟩ <;> rw [e]
      · simp [lab4, h]
      · obtain ⟨i, v⟩ := x
        change i = k at h; change v = _ at hp; subst h hp; simp [lab4, mB]
      · obtain ⟨i, v⟩ := x
        change i = k at h; change v = _ at hz; subst h hz; simp [lab4]
    rw [m x hx, m y hy, e]
  let Q : V B A J → Prop := fun x => x.1 = k ∧ isCyc x.2
  let f : V B A J → Label := fun x => match x.2 with
    | .y => 0 | .z1 => 1 | .z2 => 2 | .f1 => 3 | .f2 => 4 | _ => 5
  have tq : Tree (adj (B := B) (A := A) (J := J)) Q (lab4 k) := by
    refine Tree.small (f := f) ?_ _
    rintro ⟨i, v⟩ ⟨j, w⟩ ⟨hi, hv⟩ ⟨hj, hw⟩ e
    change i = k at hi
    change j = k at hj
    subst hi hj
    rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> (try exact hv.elim) <;>
      rcases w with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> (try exact hw.elim) <;>
      first | rfl | exact absurd e (by simp [f])
  have l6 {x : V B A J} (hx : pres3 k x) (e : lab4 k x = 6) : x.1 = k ∧ ∃ w, x.2 = .hv (.wall w) := by
    rcases lab4_cases hx with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨hk, z, hz, h⟩ | ⟨_, hc, h⟩ <;> rw [h] at e
    · exact absurd (mB_eq e (by decide)) (lam_ne_six _ _)
    · exact absurd e (by decide)
    · rcases psi_eq (mB_eq e (by decide)) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hc⟩ | ⟨h, _⟩ <;>
        first | exact absurd h (by decide) | skip
      obtain ⟨w, rfl⟩ := output_four hc
      exact ⟨hk, w, hz⟩
    · rcases x with ⟨_, _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;>
        first | exact hc.elim | exact absurd e (by simp [cycLab])
  have l3 {x : V B A J} (hx : pres3 k x) (e : lab4 k x = 3) : x.1 < k ∧ x.2.role = .four := by
    rcases lab4_cases hx with ⟨h, h'⟩ | ⟨_, _, h'⟩ | ⟨hk, z, hz, h'⟩ | ⟨_, hc, h'⟩ <;> rw [h'] at e
    · exact ⟨h, lam_three.mp (mB_eq e (by decide))⟩
    · exact absurd e (by decide)
    · exact absurd (mB_eq e (by decide)) (psi_ne_three _)
    · rcases x with ⟨_, _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;>
        first | exact hc.elim | exact absurd e (by simp [cycLab])
  have l0 {x : V B A J} (hx : pres3 k x) (e : lab4 k x = 0) :
      (x.1 < k ∧ x.2.role = .one ∧ ¬ (x.1.val + 1 = k.val ∧ x.2.front = true)) ∨
      (x.1 = k ∧ ∃ z, x.2 = .hv z ∧ output z = 2) ∨ x = (k, .y) := by
    rcases lab4_cases hx with ⟨h, h'⟩ | ⟨_, _, h'⟩ | ⟨hk, z, hz, h'⟩ | ⟨hk, hc, h'⟩ <;> rw [h'] at e
    · exact .inl ⟨h, (lam_low .one (.inl rfl)).mp (mB_eq e (by decide))⟩
    · exact absurd e (by decide)
    · rcases psi_eq (mB_eq e (by decide)) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hc⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        first | exact absurd h (by decide) | exact .inr (.inl ⟨hk, z, hz, hc⟩)
    · obtain ⟨i, v⟩ := x
      change i = k at hk
      subst hk
      rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        first | exact hc.elim | exact .inr (.inr rfl) | exact absurd e (by simp [cycLab])
  have l5 {x : V B A J} (hx : pres3 k x) (e : lab4 k x = 5) : x = (k, .f1) ∨ x = (k, .f2) := by
    rcases lab4_cases hx with ⟨h, h'⟩ | ⟨_, _, h'⟩ | ⟨hk, z, hz, h'⟩ | ⟨hk, hc, h'⟩ <;> rw [h'] at e
    · exact absurd e (mB_ne_five _)
    · exact absurd e (by decide)
    · exact absurd e (mB_ne_five _)
    · obtain ⟨i, v⟩ := x
      change i = k at hk
      subst hk
      rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        first | exact hc.elim | exact .inl rfl | exact .inr rfl | exact absurd e (by simp [cycLab])
  have l4 {x : V B A J} (hx : pres3 k x) (e : lab4 k x = 4) :
      (x.1 < k ∧ x.1.val + 1 = k.val ∧ (x.2 = .f1 ∨ x.2 = .f2)) ∨
      (x.1 = k ∧ ∃ z, x.2 = .hv z ∧ output z = 0) ∨ x = (k, .z1) ∨ x = (k, .z2) := by
    rcases lab4_cases hx with ⟨h, h'⟩ | ⟨_, _, h'⟩ | ⟨hk, z, hz, h'⟩ | ⟨hk, hc, h'⟩ <;> rw [h'] at e
    · exact .inl ⟨h, lam_four.mp (mB_eq e (by decide))⟩
    · exact absurd e (by decide)
    · rcases psi_eq (mB_eq e (by decide)) with ⟨_, hc⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        first | exact absurd h (by decide) | exact .inr (.inl ⟨hk, z, hz, hc⟩)
    · obtain ⟨i, v⟩ := x
      change i = k at hk
      subst hk
      rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        first | exact hc.elim | exact .inr (.inr (.inl rfl)) | exact .inr (.inr (.inr rfl)) |
          exact absurd e (by simp [cycLab])
  have wall_k {w : A.W} {v : Loc A J} (hv : v.ticks = true) :
      adj ((k, .hv (.wall w)) : V B A J) (k, v) := by
    rw [adj_same]
    rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp_all [Loc.inside, Loc.ticks]
  have comp : ∀ a b : V B A J, pres3 k a → pres3 k b → R4 (lab4 k a) (lab4 k b) → adj a b := by
    intro a b ha hb r
    rcases r with ⟨ea, eb⟩ | ⟨ea, eb⟩
    · obtain ⟨hk, w, hw⟩ := l6 ha ea
      obtain ⟨i, v⟩ := a
      change i = k at hk
      change v = _ at hw
      subst hk hw
      rcases eb with eb | eb
      · rcases l0 hb eb with ⟨bo, br, bf⟩ | ⟨bk, z, hz, hc⟩ | rfl
        · refine sym _ _ ((adj_old bo).mpr ⟨?_, fun ⟨c1, c2, _⟩ => bf ⟨c1.symm, c2⟩⟩)
          change readsOf 4 b.2.role = true
          rw [br]; rfl
        · obtain ⟨j, u⟩ := b
          change j = i at bk
          change u = _ at hz
          subst bk hz
          obtain ⟨x, rfl, hx⟩ := output_aux (.inl hc)
          exact sym _ _ (adj_same.mpr (A.clean x hx w))
        · exact wall_k rfl
      · rcases l5 hb eb with rfl | rfl <;> exact wall_k rfl
    · obtain ⟨ao, ar⟩ := l3 ha ea
      have later_four {w : Loc A J} (hw : w.reads .four = true) : adj a (k, w) :=
        (adj_old ao).mpr ⟨ar ▸ hw, fun h => by rw [four_not_front ar] at h; exact Bool.false_ne_true h.2.1⟩
      rcases eb with eb | eb
      · rcases l4 hb eb with ⟨_, h1, h2⟩ | ⟨bk, z, hz, hc⟩ | rfl | rfl
        · exact four_sees_front ao ar h1 (by rcases h2 with h2 | h2 <;> simp [h2])
        · obtain ⟨j, u⟩ := b
          change j = k at bk
          change u = _ at hz
          subst bk hz
          exact later_four (by change readsOf (output z) .four = true; rw [hc]; rfl)
        · exact later_four rfl
        · exact later_four rfl
      · rcases l5 hb eb with rfl | rfl <;> exact later_four rfl
  refine Tree.glue_rel sym t1 tq ?_ (fun c d => R4 c d ∨ R4 d c) ?_ ?_ ?_
  · rintro ⟨i, v⟩ hx ⟨hi, hc⟩
    change i = k at hi
    subst hi
    rcases hx with (h | ⟨_, p, hp, _⟩) | ⟨_, z, hz⟩
    · exact lt_irrefl _ h
    · change v = _ at hp; subst hp; exact hc
    · change v = _ at hz; subst hz; exact hc
  · intro c d; unfold R4; revert c d; decide
  · rintro ⟨i, v⟩ ⟨j, w⟩ hx ⟨hj, hc⟩ e
    change j = k at hj
    subst hj
    left
    rcases hx with (hi | ⟨hi, p, hp, _⟩) | ⟨hi, z, hz⟩
    · change i < j at hi
      rw [adj_old hi] at e
      have lx : lab4 j (i, v) = mB (lam j.val (i, v)) := by simp [lab4, hi]
      rw [lx]
      rcases w with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> (try exact hc.elim)
      · exact absurd e.1 (by simp [Loc.reads])
      all_goals
        have hr : v.role = .four := by
          have := e.1; revert this; cases v.role <;> simp [Loc.reads]
        right
        refine ⟨by rw [(lam_three (x := (i, v))).mpr hr]; rfl, by simp [lab4, cycLab]⟩
    · change i = j at hi
      change v = _ at hp
      subst hi hp
      exfalso
      rw [adj_same] at e
      rcases w with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> (try exact hc.elim) <;>
        simp [Loc.inside, Loc.cyc] at e
    · change i = j at hi
      change v = _ at hz
      subst hi hz
      rw [adj_same] at e
      rcases z with x | u | x
      · rcases w with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> (try exact hc.elim) <;>
          simp [Loc.inside] at e
      · have lx : lab4 i ((i, .hv (.wall u)) : V B A J) = 6 := by simp [lab4, mB, psi, output]
        rw [lx]
        left
        rcases w with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> (try exact hc.elim) <;>
          first
            | (simp [Loc.inside, Loc.ticks] at e; done)
            | exact ⟨rfl, by simp [lab4, cycLab]⟩
      · rcases w with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> (try exact hc.elim) <;>
          simp [Loc.inside] at e
  · rintro a b ha hb (r | r)
    · exact comp a b ha hb r
    · exact sym _ _ (comp b a hb ha r)

/-! ## The vertices `h`, `g` and `u` -/

def mF (c : Label) : Label := if c = 4 then 0 else c
def mW (c : Label) : Label := if c = 6 then 3 else c
def mH (c : Label) : Label := if c = 4 then 2 else c

theorem mF_ne_four (c : Label) : mF c ≠ 4 := by revert c; decide

theorem mF_mB_lam (k : ℕ) (x : V B A J) : mF (mB (lam k x)) = base x.2.role := by
  rcases lam_cases k x with ⟨e, _⟩ | ⟨_, h, e⟩ | ⟨_, h, e⟩ <;> rw [e]
  · cases x.2.role <;> rfl
  · rcases h with h | h <;> rw [h] <;> rfl
  · rw [h]; rfl

theorem chain_base (c : Color) : mH (mW (mF (mB (psi c)))) = base (roleOf c) := by
  revert c; decide

theorem chain_three {c : Color} (h : mW (mF (mB (psi c))) = 3) : c = 4 := by
  revert c h; decide

theorem chain_ne_four (c : Color) : mW (mF (mB (psi c))) ≠ 4 := by revert c; decide

theorem chain_ne_six (c : Color) : mW (mF (mB (psi c))) ≠ 6 := by revert c; decide

theorem mF_six {c : Color} (h : mF (mB (psi c)) = 6) : c = 4 := by revert c h; decide

theorem base_roleOf_three {c : Color} (h : base (roleOf c) = 3) : c = 4 := by revert c h; decide

theorem base_ne_four (r : Role) : base r ≠ 4 := by cases r <;> decide
theorem base_ne_five (r : Role) : base r ≠ 5 := by cases r <;> decide
theorem base_ne_six (r : Role) : base r ≠ 6 := by cases r <;> decide

theorem base_three {r : Role} (h : base r = 3) : r = .four := by cases r <;> first | rfl | exact absurd h (by decide)

def lab6 (k : Fin B) (x : V B A J) : Label :=
  if x.1 < k then base x.2.role else match x.2 with
    | .probe _ => 2
    | .hv z => mF (mB (psi (output z)))
    | .h => 4
    | v => mF (cycLab v)

def lab8 (k : Fin B) (x : V B A J) : Label :=
  if x.1 < k then base x.2.role else match x.2 with
    | .probe _ => 2
    | .hv z => mW (mF (mB (psi (output z))))
    | .h => 4
    | .g => 6
    | v => mF (cycLab v)

def lab10 (k : Fin B) (x : V B A J) : Label :=
  if x.1 < k then base x.2.role else match x.2 with
    | .probe _ => 2
    | .hv z => base (roleOf (output z))
    | .h => 2
    | .g => 6
    | .u1 => 0
    | .u2 => 1
    | .u4 => 3
    | v => mF (cycLab v)

@[simp] theorem lab6_hv (k : Fin B) (z : Vertex A J) :
    lab6 k ((k, .hv z) : V B A J) = mF (mB (psi (output z))) := by simp [lab6]

@[simp] theorem lab8_hv (k : Fin B) (z : Vertex A J) :
    lab8 k ((k, .hv z) : V B A J) = mW (mF (mB (psi (output z)))) := by simp [lab8]

@[simp] theorem lab10_hv (k : Fin B) (z : Vertex A J) :
    lab10 k ((k, .hv z) : V B A J) = base (roleOf (output z)) := by simp [lab10]

theorem old10' {k : Fin B} {x : V B A J} (h : x.1 < k) : lab10 k x = base x.2.role := by
  simp [lab10, h]

/-- The order in which the last vertices of a block are added. -/
def stageOf : Loc A J → ℕ
  | .g => 1 | .u1 => 2 | .u2 => 3 | .u4 => 4
  | _ => 0

theorem stageOf_lt (v : Loc A J) : stageOf v < 5 := by cases v <;> simp [stageOf]

def blockSet (k : Fin B) (n : ℕ) (x : V B A J) : Prop := x.1 < k ∨ (x.1 = k ∧ stageOf x.2 < n)

theorem blockSet_le {k : Fin B} {n : ℕ} {x : V B A J} (h : blockSet k n x) : x.1 < k ∨ x.1 = k := by
  rcases h with h | ⟨h, _⟩
  · exact .inl h
  · exact .inr h

theorem blockSet_add {k : Fin B} {n : ℕ} {v : Loc A J} (hv : stageOf v = n)
    (huniq : ∀ w : Loc A J, stageOf w = n → w = v) (x : V B A J) :
    blockSet k (n + 1) x ↔ blockSet k n x ∨ x = (k, v) := by
  obtain ⟨i, w⟩ := x
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact .inl (.inl h)
    · change stageOf w < n + 1 at h2
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | h2
      · exact .inl (.inr ⟨h1, h2⟩)
      · right
        change i = k at h1
        rw [h1, huniq w h2]
  · rintro ((h | ⟨h1, h2⟩) | h)
    · exact .inl h
    · exact .inr ⟨h1, Nat.lt_succ_of_lt h2⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact .inr ⟨rfl, by change stageOf w < n + 1; omega⟩

theorem mW_base (r : Role) : mW (base r) = base r := by cases r <;> rfl
theorem mH_base (r : Role) : mH (base r) = base r := by cases r <;> rfl

theorem reads_g {r : Role} (h : Loc.reads (Loc.g : Loc A J) r = true) : r = .four := by
  revert h; cases r <;> simp [Loc.reads]

theorem reads_u {v : Loc A J} (hv : v = .u1 ∨ v = .u2 ∨ v = .u4) (r : Role) :
    Loc.reads v r = false := by
  rcases hv with rfl | rfl | rfl <;> cases r <;> rfl

theorem pres3_cases {k : Fin B} {x : V B A J} (hx : pres3 k x) :
    x.1 < k ∨ (x.1 = k ∧ ((∃ p, x.2 = .probe p) ∨ (∃ z, x.2 = .hv z) ∨ isCyc x.2)) := by
  rcases hx with ((h | ⟨h, p, hp, _⟩) | ⟨h, z, hz⟩) | ⟨h, hc⟩
  · exact .inl h
  · exact .inr ⟨h, .inl ⟨p, hp⟩⟩
  · exact .inr ⟨h, .inr (.inl ⟨z, hz⟩)⟩
  · exact .inr ⟨h, .inr (.inr hc)⟩

theorem old6' {k : Fin B} {x : V B A J} (h : x.1 < k) : lab6 k x = base x.2.role := by
  simp [lab6, h]

theorem old8' {k : Fin B} {x : V B A J} (h : x.1 < k) : lab8 k x = base x.2.role := by
  simp [lab8, h]

theorem in_block {k : Fin B} {v w : Loc A J} : adj ((k, v) : V B A J) (k, w) ↔ Loc.inside v w :=
  adj_same

theorem stage4a (sA : A.Symm) (sJ : J.Symm) {k : Fin B}
    (t : Tree (adj (B := B) (A := A) (J := J)) (pres3 k) (lab4 k)) :
    Tree (adj (B := B) (A := A) (J := J)) (blockSet k 1) (lab8 k) := by
  have sym := fun x y (e : adj x y) => adj_symm (B := B) sA sJ e
  -- step one: merge `F` and add `h`
  have t1 : Tree (adj (B := B) (A := A) (J := J)) (pres3 k) (lab6 k) := by
    refine t.map _ fun x y hx hy e => ?_
    have m (x : V B A J) (hx : pres3 k x) : lab6 k x = mF (lab4 k x) := by
      rcases lab4_cases hx with ⟨h, e⟩ | ⟨h, ⟨p, hp⟩, e⟩ | ⟨h, z, hz, e⟩ | ⟨h, hc, e⟩ <;> rw [e]
      · rw [old6' h, mF_mB_lam]
      all_goals
        obtain ⟨i, v⟩ := x
        change i = k at h
        subst h
      · change v = _ at hp; subst hp; simp [lab6, mF]
      · change v = _ at hz; subst hz; simp [lab6]
      · rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          first | exact hc.elim | simp [lab6, cycLab]
    rw [m x hx, m y hy, e]
  have t2 := Tree.add sym t1 ((k, .h) : V B A J)
    (by
      intro hx
      rcases pres3_cases hx with h | ⟨_, ⟨p, hp⟩ | ⟨z, hz⟩ | hc⟩
      · exact lt_irrefl _ h
      · cases hp
      · cases hz
      · exact hc)
    (by
      intro x hx
      have : lab6 k ((k, .h) : V B A J) = 4 := by simp [lab6]
      rw [this]
      rcases pres3_cases hx with h | ⟨hk, ⟨p, hp⟩ | ⟨z, hz⟩ | hc⟩
      · rw [old6' h]; exact base_ne_four _
      all_goals
        obtain ⟨i, v⟩ := x
        change i = k at hk
        subst hk
      · change v = _ at hp; subst hp; simp [lab6]
      · change v = _ at hz; subst hz; rw [lab6_hv]; exact mF_ne_four _
      · rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          first | exact hc.elim | simp [lab6, cycLab, mF])
    (by
      intro x hx e u hu eu
      -- the only neighbors of `h` are the clock vertices of the block
      have clockOf {x : V B A J} (hx : pres3 k x) (e : adj x (k, .h)) :
          ∃ w, x = (k, .hv (.wall w)) := by
        rcases pres3_cases hx with h | ⟨hk, ⟨p, hp⟩ | ⟨z, hz⟩ | hc⟩
        · rw [adj_old h] at e; exact absurd e.1 (by simp [Loc.reads])
        all_goals
          obtain ⟨i, v⟩ := x
          change i = k at hk
          subst hk
          rw [in_block] at e
        · change v = _ at hp; subst hp; simp [Loc.inside, Loc.cyc] at e
        · change v = _ at hz; subst hz
          rcases z with _ | w | _ <;> simp [Loc.inside] at e
          exact ⟨w, rfl⟩
        · rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            first | exact hc.elim | simp [Loc.inside, Loc.cyc] at e
      obtain ⟨w, rfl⟩ := clockOf hx e
      have l6 : lab6 k ((k, .hv (.wall w)) : V B A J) = 6 := by simp [lab6, mF, mB, psi, output]
      rw [l6] at eu
      rcases pres3_cases hu with h | ⟨hk, ⟨p, hp⟩ | ⟨z, hz⟩ | hc⟩
      · rw [old6' h] at eu; exact absurd eu (base_ne_six _)
      all_goals
        obtain ⟨i, v⟩ := u
        change i = k at hk
        subst hk
      · change v = _ at hp; subst hp; simp [lab6] at eu
      · change v = _ at hz; subst hz
        rw [lab6_hv] at eu
        obtain ⟨w', rfl⟩ := output_four (mF_six eu)
        exact in_block.mpr rfl
      · rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          first | exact hc.elim | simp [lab6, cycLab, mF] at eu)
  -- step two: merge the clock into class three
  have m8 : ∀ {x : V B A J}, blockSet k 1 x → lab8 k x = mW (lab6 k x) := by
    rintro ⟨i, v⟩ (h | ⟨hk, hs⟩)
    · rw [old8' h, old6' h, mW_base]
    · change i = k at hk
      change stageOf v < 1 at hs
      subst hk
      rcases v with z | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | p <;> simp [stageOf] at hs
      · rw [lab8_hv, lab6_hv]
      all_goals simp [lab8, lab6, mW, mF, cycLab]
  have t3 : Tree (adj (B := B) (A := A) (J := J)) (blockSet k 1) (lab8 k) := by
    refine (t2.congr (Q := blockSet k 1) ?_ (fun _ _ => rfl)).map _
      (fun x y hx hy e => by rw [m8 hx, m8 hy, e])
    rintro ⟨i, v⟩
    constructor
    · rintro (h | ⟨hk, hs⟩)
      · exact .inl (.inl (.inl (.inl h)))
      · change i = k at hk
        change stageOf v < 1 at hs
        subst hk
        rcases v with z | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | p <;> simp [stageOf] at hs
        · exact .inl (.inl (.inr ⟨rfl, z, rfl⟩))
        · exact .inl (.inr ⟨rfl, trivial⟩)
        · exact .inl (.inr ⟨rfl, trivial⟩)
        · exact .inl (.inr ⟨rfl, trivial⟩)
        · exact .inl (.inr ⟨rfl, trivial⟩)
        · exact .inl (.inr ⟨rfl, trivial⟩)
        · exact .inr rfl
        · exact .inl (.inl (.inl (.inr ⟨rfl, p, rfl, p.isLt⟩)))
    · rintro (hx | h)
      · rcases pres3_cases hx with h | ⟨hk, ⟨p, hp⟩ | ⟨z, hz⟩ | hc⟩
        · exact .inl h
        · refine .inr ⟨hk, ?_⟩
          change v = _ at hp
          subst hp
          simp [stageOf]
        · refine .inr ⟨hk, ?_⟩
          change v = _ at hz
          subst hz
          simp [stageOf]
        · refine .inr ⟨hk, ?_⟩
          change isCyc v at hc
          change stageOf v < 1
          rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            first | exact hc.elim | simp [stageOf]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact .inr ⟨rfl, by simp [stageOf]⟩
  exact t3

theorem stage4b (sA : A.Symm) (sJ : J.Symm) {k : Fin B}
    (t3 : Tree (adj (B := B) (A := A) (J := J)) (blockSet k 1) (lab8 k)) :
    Tree (adj (B := B) (A := A) (J := J)) (blockSet k 2) (lab10 k) := by
  have sym := fun x y (e : adj x y) => adj_symm (B := B) sA sJ e
  -- step three: add `g`
  have g_nbr : ∀ {x : V B A J}, blockSet k 1 x → adj x (k, .g) → lab8 k x = 3 ∨ x = (k, .h) := by
    rintro ⟨i, v⟩ (h | ⟨hk, hs⟩) e
    · have hr := reads_g ((adj_old h).mp e).1
      left
      rw [old8' h]
      change base v.role = 3
      rw [hr]; rfl
    · change i = k at hk
      change stageOf v < 1 at hs
      subst hk
      rw [in_block] at e
      rcases v with z | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | p <;> simp [stageOf] at hs
      · rcases z with _ | w | _ <;> simp [Loc.inside, Loc.ticks] at e
        left
        simp [lab8, mW, mF, mB, psi, output]
      all_goals simp [Loc.inside, Loc.cyc] at e
      exact .inr rfl
  have c3 : ∀ {u : V B A J}, blockSet k 1 u → lab8 k u = 3 → adj u (k, .g) := by
    rintro ⟨i, v⟩ (h | ⟨hk, hs⟩) e
    · rw [old8' h] at e
      have hr : v.role = .four := base_three e
      refine (adj_old h).mpr ⟨?_, fun h' => by simp [Loc.clock] at h'⟩
      change Loc.reads .g v.role = true
      rw [hr]; rfl
    · change i = k at hk
      change stageOf v < 1 at hs
      subst hk
      rcases v with z | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | p <;> simp [stageOf] at hs
      · rw [lab8_hv] at e
        obtain ⟨w, rfl⟩ := output_four (chain_three e)
        exact in_block.mpr rfl
      all_goals simp [lab8, cycLab, mF] at e
  have c4 : ∀ {u : V B A J}, blockSet k 1 u → lab8 k u = 4 → u = (k, .h) := by
    rintro ⟨i, v⟩ (h | ⟨hk, hs⟩) e
    · rw [old8' h] at e
      exact absurd e (base_ne_four _)
    · change i = k at hk
      change stageOf v < 1 at hs
      subst hk
      rcases v with z | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | p <;> simp [stageOf] at hs
      · rw [lab8_hv] at e
        exact absurd e (chain_ne_four _)
      all_goals first | rfl | simp [lab8, cycLab, mF] at e
  have t4 := Tree.add sym t3 ((k, .g) : V B A J)
    (by
      rintro (h | ⟨_, hs⟩)
      · exact lt_irrefl _ h
      · simp [stageOf] at hs)
    (by
      rintro ⟨i, v⟩ hx
      have lg : lab8 k ((k, .g) : V B A J) = 6 := by simp [lab8]
      rw [lg]
      rcases hx with h | ⟨hk, hs⟩
      · rw [old8' h]; exact base_ne_six _
      · change i = k at hk
        change stageOf v < 1 at hs
        subst hk
        rcases v with z | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | p <;> simp [stageOf] at hs
        · rw [lab8_hv]; exact chain_ne_six _
        all_goals simp [lab8, cycLab, mF])
    (by
      intro x hx e u hu eu
      rcases g_nbr hx e with h3 | rfl
      · exact c3 hu (eu.trans h3)
      · rw [c4 hu (eu.trans (by simp [lab8]))]
        exact in_block.mpr rfl)
  have t4' : Tree (adj (B := B) (A := A) (J := J)) (blockSet k 2) (lab8 k) :=
    t4.congr (blockSet_add rfl (by intro w hw; cases w <;> simp_all [stageOf])) (fun _ _ => rfl)
  -- step four: merge `h` into class two
  have m10 : ∀ {x : V B A J}, blockSet k 2 x → lab10 k x = mH (lab8 k x) := by
    rintro ⟨i, v⟩ (h | ⟨hk, hs⟩)
    · rw [old10' h, old8' h, mH_base]
    · change i = k at hk
      change stageOf v < 2 at hs
      subst hk
      rcases v with z | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | p <;> simp [stageOf] at hs
      · rw [lab10_hv, lab8_hv, chain_base]
      all_goals simp [lab10, lab8, mH, mF, cycLab]
  have t5 : Tree (adj (B := B) (A := A) (J := J)) (blockSet k 2) (lab10 k) :=
    t4'.map _ (fun x y hx hy e => by rw [m10 hx, m10 hy, e])
  exact t5

theorem iso_u {k : Fin B} (v : Loc A J) (hv : v = .u1 ∨ v = .u2) :
  ∀ x : V B A J, x.1 < k ∨ x.1 = k → ¬ adj x (k, v) := by
  rintro ⟨i, w⟩ (h | h) e
  · have r := ((adj_old h).mp e).1
    rw [reads_u (by rcases hv with rfl | rfl <;> simp)] at r
    exact Bool.false_ne_true r
  · change i = k at h
    subst h
    rw [in_block] at e
    rcases hv with rfl | rfl <;>
      rcases w with z | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | p <;>
      (try rcases z with _ | _ | _) <;> simp [Loc.inside, Loc.cyc, Loc.ticks] at e

theorem stage4c (sA : A.Symm) (sJ : J.Symm) {k : Fin B}
    (t5 : Tree (adj (B := B) (A := A) (J := J)) (blockSet k 2) (lab10 k)) :
    Tree (adj (B := B) (A := A) (J := J)) (blockSet k 4) (lab10 k) := by
  have sym := fun x y (e : adj x y) => adj_symm (B := B) sA sJ e
  -- step five: the isolated vertices `u1` and `u2`
  have t6 := Tree.add_iso sym t5 ((k, .u1) : V B A J)
    (by rintro (h | ⟨_, hs⟩); exact lt_irrefl _ h; simp [stageOf] at hs)
    (fun x hx => iso_u _ (.inl rfl) x (blockSet_le hx))
  have t6' : Tree (adj (B := B) (A := A) (J := J)) (blockSet k 3) (lab10 k) :=
    t6.congr (blockSet_add rfl (by intro w hw; cases w <;> simp_all [stageOf])) (fun _ _ => rfl)
  have t7 := Tree.add_iso sym t6' ((k, .u2) : V B A J)
    (by rintro (h | ⟨_, hs⟩); exact lt_irrefl _ h; simp [stageOf] at hs)
    (fun x hx => iso_u _ (.inr rfl) x (blockSet_le hx))
  have t7' : Tree (adj (B := B) (A := A) (J := J)) (blockSet k 4) (lab10 k) :=
    t7.congr (blockSet_add rfl (by intro w hw; cases w <;> simp_all [stageOf])) (fun _ _ => rfl)
  exact t7'

theorem stage4d (sA : A.Symm) (sJ : J.Symm) {k : Fin B}
    (t7' : Tree (adj (B := B) (A := A) (J := J)) (blockSet k 4) (lab10 k)) :
    Tree (adj (B := B) (A := A) (J := J)) (fun x => x.1 < k ∨ x.1 = k) (lab10 k) := by
  have sym := fun x y (e : adj x y) => adj_symm (B := B) sA sJ e
  -- step six: `u4` on class three, joined to `F` and `G`
  have l56 : ∀ {x : V B A J}, x.1 < k ∨ x.1 = k → (lab10 k x = 5 ∨ lab10 k x = 6) →
      x = (k, .f1) ∨ x = (k, .f2) ∨ x = (k, .g) := by
    rintro ⟨i, v⟩ (h | h) e
    · rw [old10' h] at e
      rcases e with e | e
      · exact absurd e (base_ne_five _)
      · exact absurd e (base_ne_six _)
    · change i = k at h
      subst h
      rcases v with z | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | p
      · rw [lab10_hv] at e
        rcases e with e | e
        · exact absurd e (base_ne_five _)
        · exact absurd e (base_ne_six _)
      all_goals first
        | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
        | simp [lab10, cycLab, mF] at e
  have l3 : ∀ {x : V B A J}, x.1 < k ∨ x.1 = k → lab10 k x = 3 →
      (x.1 < k ∧ x.2.role = .four) ∨ (∃ w, x = (k, .hv (.wall w))) ∨ x = (k, .u4) := by
    rintro ⟨i, v⟩ (h | h) e
    · rw [old10' h] at e
      exact .inl ⟨h, base_three e⟩
    · change i = k at h
      subst h
      rcases v with z | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | p
      · rw [lab10_hv] at e
        obtain ⟨w, rfl⟩ := output_four (base_roleOf_three e)
        exact .inr (.inl ⟨w, rfl⟩)
      all_goals first | exact .inr (.inr rfl) | simp [lab10, cycLab, mF] at e
  have front_sees : ∀ {a b : V B A J}, (a = (k, .f1) ∨ a = (k, .f2) ∨ a = (k, .g)) →
      ((b.1 < k ∧ b.2.role = .four) ∨ (∃ w, b = (k, .hv (.wall w))) ∨ b = (k, .u4)) → adj a b := by
    rintro a b ha hb
    rcases hb with ⟨hj, hr⟩ | ⟨w, rfl⟩ | rfl
    · refine sym _ _ ?_
      rcases ha with rfl | rfl | rfl <;>
        exact (adj_old hj).mpr ⟨by rw [hr]; rfl,
          fun h' => by simp [Loc.clock] at h'⟩
    · rcases ha with rfl | rfl | rfl <;> exact in_block.mpr rfl
    · rcases ha with rfl | rfl | rfl <;> exact in_block.mpr rfl
  have lu4 : lab10 k ((k, .u4) : V B A J) = 3 := by simp [lab10]
  have t8 := Tree.glue_rel sym t7' (Tree.single ((k, .u4) : V B A J) (lab10 k))
    (by rintro x (h | ⟨_, hs⟩) rfl; exact lt_irrefl _ h; simp [stageOf] at hs)
    (fun c d => ((c = 5 ∨ c = 6) ∧ d = 3) ∨ ((d = 5 ∨ d = 6) ∧ c = 3))
    (by intro c d; revert c d; decide)
    (by
      rintro ⟨i, v⟩ y hx rfl e
      left
      refine ⟨?_, lu4⟩
      rcases blockSet_le hx with h | h
      · have r := ((adj_old h).mp e).1
        rw [reads_u (by simp)] at r
        exact absurd r Bool.false_ne_true
      · change i = k at h
        subst h
        rw [in_block] at e
        rcases v with z | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | p <;>
          (try rcases z with _ | _ | _) <;> simp [Loc.inside, Loc.cyc, Loc.ticks] at e <;>
          simp [lab10, cycLab, mF])
    (by
      have all (x : V B A J) (hx : blockSet k 4 x ∨ x = (k, .u4)) : x.1 < k ∨ x.1 = k := by
        rcases hx with hx | rfl
        · exact blockSet_le hx
        · exact .inr rfl
      rintro a b ha hb (⟨ea, eb⟩ | ⟨eb, ea⟩)
      · exact front_sees (l56 (all a ha) ea) (l3 (all b hb) eb)
      · exact sym _ _ (front_sees (l56 (all b hb) eb) (l3 (all a ha) ea)))
  refine t8.congr (fun x => ?_) (fun _ _ => rfl)
  refine Iff.trans ?_ (blockSet_add (k := k) (n := 4) (v := .u4) rfl
    (by intro w hw; cases w <;> simp_all [stageOf]) x)
  obtain ⟨i, v⟩ := x
  constructor
  · rintro (h | h)
    · exact .inl h
    · exact .inr ⟨h, stageOf_lt v⟩
  · exact blockSet_le

/-! ## One block -/

def fin (c : Label) : Label := if c = 5 then 4 else if c = 6 then 5 else c

theorem fin_base (r : Role) : fin (base r) = base r := by cases r <;> rfl

theorem stage5 {k : Fin B}
    (t : Tree (adj (B := B) (A := A) (J := J)) (fun x => x.1 < k ∨ x.1 = k) (lab10 k)) :
    Tree (adj (B := B) (A := A) (J := J)) (fun x => x.1.val < k.val + 1) (lam (k.val + 1)) := by
  refine (t.map (lam (k.val + 1)) fun x y hx hy e => ?_).congr (fun x => ?_) (fun _ _ => rfl)
  · have m : ∀ {x : V B A J}, x.1 < k ∨ x.1 = k → lam (k.val + 1) x = fin (lab10 k x) := by
      rintro ⟨i, v⟩ (h | h)
      · have h' : ¬ i.val + 1 = k.val + 1 := by
          have : i.val < k.val := h
          omega
        have l : lam (k.val + 1) ((i, v) : V B A J) = base v.role := by
          unfold lam; exact if_neg h'
        rw [l, old10' h, fin_base]
      · change i = k at h
        subst h
        rcases v with z | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | p
        · rw [lab10_hv]; simp [lam, frontLab, Loc.role, fin_base]
        all_goals simp [lam, frontLab, Loc.role, lab10, cycLab, mF, fin, base]
    rw [m hx, m hy, e]
  · obtain ⟨i, v⟩ := x
    change i.val < k.val + 1 ↔ i < k ∨ i = k
    rw [Fin.lt_def, Fin.ext_iff]
    omega

/-! ## All blocks -/

theorem blocks (sA : A.Symm) (sJ : J.Symm) (hH : Feasible A J (fun _ => True)) :
    ∀ n ≤ B, Tree (adj (B := B) (A := A) (J := J)) (fun x => x.1.val < n) (lam n)
  | 0, _ => .leaf _ _ fun _ _ hx _ => absurd hx (Nat.not_lt_zero _)
  | n + 1, h => by
    let k : Fin B := ⟨n, h⟩
    have t := (blocks sA sJ hH n (Nat.le_of_succ_le h)).congr
      (Q := fun x : V B A J => x.1 < k) (fun _ => Fin.lt_def) (fun _ _ => rfl)
    exact stage5 (k := k) (stage4d sA sJ (stage4c sA sJ (stage4b sA sJ (stage4a sA sJ
      (stage3 sA sJ (stage2 sA sJ hH (stage1 sA sJ t 7 le_rfl)))))))

/-- **Lemma upper.** A feasible prescribed instance gives seven labels for the ordinary
graph. -/
theorem upper (sA : A.Symm) (sJ : J.Symm) (iA : A.Irrefl) (iJ : J.Irrefl)
    (hH : Feasible A J (fun _ => True)) :
    ∃ l : V B A J → Label, Tree (graph (B := B) sA sJ iA iJ).Adj (fun _ => True) l :=
  ⟨lam B, (blocks sA sJ hH B le_rfl).congr (fun x => iff_of_true trivial x.1.isLt)
    (fun _ _ => rfl)⟩

end Lax334601Proofs.CW7.Ordinary
