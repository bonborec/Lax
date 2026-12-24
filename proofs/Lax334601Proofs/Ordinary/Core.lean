import Lax334601Proofs.Ordinary.Cycle
import Mathlib.Data.Finset.Max

/-!
Lemma core: at each point of the interval the core occupies at least six labels, except at
points where the only extra core label is that of a clock vertex of block `i`, the five-cycle
and `h` of block `i` are absent, and the two walks reach block `i`. All such points have the
same index `i`.
-/

namespace Lax334601Proofs.CW7.Ordinary

set_option autoImplicit false

open Vertex

variable {B : ℕ} {A : Board} {J : Jobs}

namespace Setting

variable (S : Setting B A J)

/-- The fixed clock vertex of a block. -/
def wv (i : Fin B) : V B A J := (i, .hv (.wall A.w))

/-- The representative of a role. -/
def rep : Role → V B A J
  | .one => S.r1
  | .two => S.r2
  | .three => S.r3
  | .four => S.r4

@[simp] theorem rep_role (r : Role) : (S.rep r).2.role = r := by cases r <;> rfl
@[simp] theorem rep_fst (r : Role) : (S.rep r).1 = S.I := by cases r <;> rfl

theorem prep {t : ℕ} (ht : t ≤ S.c.m) (r : Role) : S.c.P t (S.rep r) := by
  cases r
  · exact S.pr1 ht
  · exact S.pr2 ht
  · exact S.pr3 ht
  · exact S.pr4 ht

/-- The core of the interval. -/
def Core (x : V B A J) : Prop :=
  x = S.r1 ∨ x = S.r2 ∨ x = S.r3 ∨ x = S.r4 ∨ x = (S.I, .f1) ∨ x = (S.I, .g) ∨
  (S.I < x.1 ∧ x.1 < S.K ∧ ((∃ w, x.2 = .hv (.wall w)) ∨ (∃ a, x.2 = cv a) ∨ x.2 = .h ∨ x.2 = .g))

theorem core_lt {x : V B A J} (h : S.Core x) : x.1 < S.K := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, h, _⟩
  all_goals first | exact S.IK | exact h

theorem core_rep (r : Role) : S.Core (S.rep r) := by
  cases r
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl rfl)))

theorem core_wv {i : Fin B} (h1 : S.I < i) (h2 : i < S.K) : S.Core (wv i) :=
  .inr (.inr (.inr (.inr (.inr (.inr ⟨h1, h2, .inl ⟨_, rfl⟩⟩)))))

theorem core_cv {i : Fin B} (h1 : S.I < i) (h2 : i < S.K) (a : Fin 5) : S.Core (i, cv a) :=
  .inr (.inr (.inr (.inr (.inr (.inr ⟨h1, h2, .inr (.inl ⟨a, rfl⟩)⟩)))))

theorem core_h {i : Fin B} (h1 : S.I < i) (h2 : i < S.K) : S.Core (i, .h) :=
  .inr (.inr (.inr (.inr (.inr (.inr ⟨h1, h2, .inr (.inr (.inl rfl))⟩)))))

theorem core_g {i : Fin B} (h1 : S.I ≤ i) (h2 : i < S.K) : S.Core (i, .g) := by
  rcases h1.lt_or_eq with h | rfl
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨h, h2, .inr (.inr (.inr rfl))⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))

theorem core_f1 {i : Fin B} (h1 : S.I ≤ i) (h2 : i < S.K) : S.Core (i, .f1) := by
  rcases h1.lt_or_eq with h | rfl
  · exact S.core_cv h h2 2
  · exact .inr (.inr (.inr (.inr (.inl rfl))))

open Classical in
/-- The labels occupied by the core. -/
noncomputable def coreLabs (t : ℕ) : Finset Label :=
  Finset.univ.filter (fun c => ∃ x, S.Core x ∧ S.c.P t x ∧ S.c.l t x = c)

theorem mem_coreLabs {t : ℕ} {x : V B A J} (h : S.Core x) (hx : S.c.P t x) :
    S.c.l t x ∈ S.coreLabs t := by
  simp only [coreLabs, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨x, h, hx, rfl⟩

/-- The four base labels. -/
def base (t : ℕ) : Finset Label :=
  {S.c.l t S.r1, S.c.l t S.r2, S.c.l t S.r3, S.c.l t S.r4}

theorem base_card {t : ℕ} (ht : t ≤ S.c.m) : (S.base t).card = 4 := by
  have IK := S.IK
  have d12 := S.roles ht (S.pr1 ht) (S.pr2 ht) IK IK (by simp)
  have d13 := S.roles ht (S.pr1 ht) (S.pr3 ht) IK IK (by simp)
  have d14 := S.roles ht (S.pr1 ht) (S.pr4 ht) IK IK (by simp)
  have d23 := S.roles ht (S.pr2 ht) (S.pr3 ht) IK IK (by simp)
  have d24 := S.roles ht (S.pr2 ht) (S.pr4 ht) IK IK (by simp)
  have d34 := S.roles ht (S.pr3 ht) (S.pr4 ht) IK IK (by simp)
  unfold base
  rw [Finset.card_insert_of_notMem (by simp [d12, d13, d14]),
    Finset.card_insert_of_notMem (by simp [d23, d24]), Finset.card_pair d34]

theorem base_sub {t : ℕ} (ht : t ≤ S.c.m) : S.base t ⊆ S.coreLabs t := by
  intro c hc
  simp only [base, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact S.mem_coreLabs (S.core_rep .one) (S.pr1 ht)
  · exact S.mem_coreLabs (S.core_rep .two) (S.pr2 ht)
  · exact S.mem_coreLabs (S.core_rep .three) (S.pr3 ht)
  · exact S.mem_coreLabs (S.core_rep .four) (S.pr4 ht)

theorem mem_base_rep {t : ℕ} (r : Role) : S.c.l t (S.rep r) ∈ S.base t := by
  cases r <;> simp [base, rep]

/-- A vertex on a base label is on the base label of its role. -/
theorem base_of_role {t : ℕ} (ht : t ≤ S.c.m) {x : V B A J} (hx : S.c.P t x) (bx : x.1 < S.K)
    (h : S.c.l t x ∈ S.base t) : S.c.l t x = S.c.l t (S.rep x.2.role) := by
  have key : ∀ r : Role, S.c.l t x = S.c.l t (S.rep r) →
      S.c.l t x = S.c.l t (S.rep x.2.role) := by
    intro r e
    by_cases hr : x.2.role = r
    · rw [hr]; exact e
    · exact absurd e (S.roles ht hx (S.prep ht r) bx (by simp [S.IK]) (by simpa using hr))
  simp only [base, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with e | e | e | e
  · exact key .one e
  · exact key .two e
  · exact key .three e
  · exact key .four e

/-- A vertex off the base label of its role is on an extra label. -/
theorem not_base {t : ℕ} (ht : t ≤ S.c.m) {x : V B A J} (hx : S.c.P t x) (bx : x.1 < S.K)
    (h : S.c.l t x ≠ S.c.l t (S.rep x.2.role)) : S.c.l t x ∉ S.base t :=
  fun m => h (S.base_of_role ht hx bx m)

/-! ## Where the walks stop -/

theorem wv_role (i : Fin B) : (wv i : V B A J).2.role = .four := rfl

theorem adj_rep_wv {r : Role} (hr : r = .one ∨ r = .two) {j : Fin B} (hj : S.I < j) :
    adj (S.rep r) (wv j) := by
  rcases hr with rfl | rfl
  · change adj ((S.I, .u1) : V B A J) (j, .hv (.wall A.w))
    exact (adj_earlier hj rfl).mpr rfl
  · change adj ((S.I, .u2) : V B A J) (j, .hv (.wall A.w))
    exact (adj_earlier hj rfl).mpr rfl

theorem front_wv {p j : Fin B} (hp : p.val + 1 = j.val) {v : Loc A J} (hv : v = .f1 ∨ v = .g) :
    ¬ adj ((p, v) : V B A J) (wv j) := by
  have h : p < j := by rw [Fin.lt_def]; omega
  unfold wv
  rw [adj_lt h]
  rcases hv with rfl | rfl <;> simp [later, Loc.front, Loc.clock, hp]

/-- A front followed by an absent clock is on an extra label. -/
theorem stop_front {t : ℕ} (ht : t ≤ S.c.m) {p j : Fin B} (hp : p.val + 1 = j.val) (hI : S.I ≤ p)
    (hK : p < S.K) {v : Loc A J} (hv : v = .f1 ∨ v = .g) (pv : S.c.P t (p, v))
    (nw : ¬ S.c.P t (wv j)) : S.c.l t (p, v) ∉ S.base t := by
  have hj : S.I < j := by rw [Fin.le_def] at hI; rw [Fin.lt_def]; omega
  refine S.not_base ht pv hK (S.sep' ht pv (S.prep ht _) nw fun iff => front_wv hp hv
    (iff.mpr (S.adj_rep_wv ?_ hj)))
  rcases hv with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

theorem stop_clock {t : ℕ} (ht : t ≤ S.c.m) {j : Fin B} (hI : S.I < j) (hK : j < S.K)
    (pw : S.c.P t (wv j)) {v : Loc A J} (hv : v = .z1 ∨ v = .h) (nv : ¬ S.c.P t (j, v)) :
    S.c.l t (wv j) ∉ S.base t := by
  refine S.not_base ht pw hK (S.sep' ht pw (S.prep ht _) nv fun iff => ?_)
  rcases hv with rfl | rfl
  · change adj ((j, .hv (.wall A.w)) : V B A J) (j, .z1) ↔
      adj ((S.I, .u4) : V B A J) (j, .z1) at iff
    have e : adj ((S.I, .u4) : V B A J) (j, .z1) := (adj_earlier hI rfl).mpr rfl
    have e' := iff.mpr e
    simp [adj_same, Loc.inside, Loc.ticks] at e'
  · change adj ((j, .hv (.wall A.w)) : V B A J) (j, .h) ↔
      adj ((S.I, .u4) : V B A J) (j, .h) at iff
    have e : adj ((j, .hv (.wall A.w)) : V B A J) (j, .h) := by
      simp [adj_same, Loc.inside, Loc.ticks]
    have e' := iff.mp e
    rw [adj_earlier hI rfl] at e'
    exact Bool.false_ne_true e'

theorem stop_z {t : ℕ} (ht : t ≤ S.c.m) {j : Fin B} (hI : S.I < j) (hK : j < S.K)
    (pz : S.c.P t (j, .z1)) (nf : ¬ S.c.P t (j, .f1)) : S.c.l t (j, .z1) ∉ S.base t := by
  refine S.not_base ht pz hK (S.sep' ht pz (S.prep ht _) nf fun iff => ?_)
  have e : adj ((j, cv 1) : V B A J) (j, cv 2) := (adj_cv 1 2).mpr rfl
  have e' := iff.mp e
  change adj ((S.I, .u1) : V B A J) (j, cv 2) at e'
  have := (adj_early_cv hI (v := .u1) rfl 2).mp e'
  exact absurd this.1 (by simp [Loc.role])

theorem stop_h {t : ℕ} (ht : t ≤ S.c.m) {j : Fin B} (hI : S.I < j) (hK : j < S.K)
    (ph : S.c.P t (j, .h)) (ng : ¬ S.c.P t (j, .g)) : S.c.l t (j, .h) ∉ S.base t := by
  refine S.not_base ht ph hK (S.sep' ht ph (S.prep ht _) ng fun iff => ?_)
  have e : adj ((j, .h) : V B A J) (j, .g) := by simp [adj_same, Loc.inside, Loc.cyc]
  have e' := iff.mp e
  change adj ((S.I, .probe 0) : V B A J) (j, .g) at e'
  rw [adj_earlier' hI rfl] at e'
  exact Bool.false_ne_true e'

/-- The two walks, block by block. -/
def G1 (t : ℕ) (j : Fin B) : Prop :=
  S.c.P t (j, .f1) ∧ (S.I < j → S.c.P t (wv j) ∧ S.c.P t (j, .z1))

def G2 (t : ℕ) (j : Fin B) : Prop :=
  S.c.P t (j, .g) ∧ (S.I < j → S.c.P t (wv j) ∧ S.c.P t (j, .h))

theorem G1_I {t : ℕ} (ht : t ≤ S.c.m) : S.G1 t S.I :=
  ⟨S.present_I ht _, fun h => absurd h (lt_irrefl _)⟩

theorem G2_I {t : ℕ} (ht : t ≤ S.c.m) : S.G2 t S.I :=
  ⟨S.present_I ht _, fun h => absurd h (lt_irrefl _)⟩

/-- The predecessor of a block after `I`. -/
theorem pred_block {j : Fin B} (hj : S.I < j) : ∃ p : Fin B, p.val + 1 = j.val ∧ S.I ≤ p := by
  refine ⟨⟨j.val - 1, by omega⟩, ?_, ?_⟩
  · have : S.I.val < j.val := hj
    simp only; omega
  · rw [Fin.le_def]; have : S.I.val < j.val := hj; simp only; omega

/-- A walk stops at a present vertex on an extra label. A clock stop comes with the walk
reaching it. -/
theorem walk (t : ℕ) (ht : t ≤ S.c.m) (G : ℕ → Fin B → Prop) (v : Loc A J) (u : Loc A J)
    (hv : v = .f1 ∨ v = .g) (hu : u = .z1 ∨ u = .h)
    (hG : ∀ j, G t j ↔ S.c.P t (j, v) ∧ (S.I < j → S.c.P t (wv j) ∧ S.c.P t (j, u)))
    (hG0 : G t S.I)
    (stop_u : ∀ j, S.I < j → j < S.K → S.c.P t (j, u) → ¬ S.c.P t (j, v) →
      S.c.l t (j, u) ∉ S.base t) :
    ∃ x, S.Core x ∧ S.c.P t x ∧ S.c.l t x ∉ S.base t ∧
      ((x.2.role = v.role ∨ x.2.role = u.role) ∨ ∃ i, x = wv i ∧ S.I < i ∧ i < S.K ∧
        ¬ S.c.P t (i, u) ∧ ∀ j, S.I ≤ j → j < i → G t j) := by
  classical
  have cv' : ∀ j, S.I ≤ j → j < S.K → S.Core (j, v) := fun j h1 h2 => by
    rcases hv with rfl | rfl
    · exact S.core_f1 h1 h2
    · exact S.core_g h1 h2
  have cu : ∀ j, S.I < j → j < S.K → S.Core (j, u) := fun j h1 h2 => by
    rcases hu with rfl | rfl
    · exact S.core_cv h1 h2 1
    · exact S.core_h h1 h2
  let bad := Finset.univ.filter (fun j : Fin B => S.I < j ∧ j < S.K ∧ ¬ G t j)
  by_cases hb : bad.Nonempty
  · set j := bad.min' hb with hj
    have mj := Finset.min'_mem bad hb
    rw [← hj] at mj
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at mj
    obtain ⟨jI, jK, nj⟩ := mj
    have below : ∀ j', S.I ≤ j' → j' < j → G t j' := by
      intro j' h1 h2
      rcases h1.lt_or_eq with h1 | rfl
      · by_contra n
        have : j' ∈ bad := by
          simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨h1, h2.trans jK, n⟩
        have := Finset.min'_le bad j' this
        rw [← hj] at this
        exact absurd h2 (not_lt.mpr this)
      · exact hG0
    obtain ⟨p, hp, pI⟩ := S.pred_block jI
    have pj : p < j := by rw [Fin.lt_def]; omega
    have gp := (hG p).mp (below p pI pj)
    rw [hG] at nj
    by_cases pw : S.c.P t (wv j)
    · by_cases pu : S.c.P t (j, u)
      · have nv : ¬ S.c.P t (j, v) := fun h => nj ⟨h, fun _ => ⟨pw, pu⟩⟩
        exact ⟨(j, u), cu j jI jK, pu, stop_u j jI jK pu nv, .inl (.inr rfl)⟩
      · exact ⟨wv j, S.core_wv jI jK, pw, S.stop_clock ht jI jK pw hu pu,
          .inr ⟨j, rfl, jI, jK, pu, below⟩⟩
    · exact ⟨(p, v), cv' p pI (pj.trans jK), gp.1,
        S.stop_front ht hp pI (pj.trans jK) hv gp.1 pw, .inl (.inl rfl)⟩
  · -- the walk reaches its end in block `K - 1`
    obtain ⟨p, hp, pI⟩ := S.pred_block S.IK
    have pK : p < S.K := by rw [Fin.lt_def]; omega
    have gp : G t p := by
      rcases pI.lt_or_eq with h | rfl
      · by_contra n
        exact hb ⟨p, by simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h, pK, n⟩⟩
      · exact hG0
    have pv := ((hG p).mp gp).1
    exact ⟨(p, v), cv' p pI pK, pv, S.stop_front ht hp pI pK hv pv (S.absent_K ht _),
      .inl (.inl rfl)⟩

/-! ## Exceptional points -/

/-- An exceptional point with index `i`. -/
def Exc (i : Fin B) (t : ℕ) : Prop :=
  S.I < i ∧ i < S.K ∧ S.c.P t (wv i) ∧
  (∀ x, S.Core x → S.c.P t x → S.c.l t x ∉ S.base t → S.c.l t x = S.c.l t (wv i)) ∧
  (∀ j, S.I ≤ j → j < i → S.G1 t j ∧ S.G2 t j) ∧
  (∀ a, ¬ S.c.P t (i, cv a)) ∧ ¬ S.c.P t (i, .h) ∧ S.c.l t (wv i) ∉ S.base t

/-- The cycle is connected. -/
theorem cyc_conn (Q : Fin 5 → Prop) (h : ∀ a b, cadj a b = true → Q a → Q b) {a : Fin 5}
    (ha : Q a) (b : Fin 5) : Q b := by
  have s0 := h 0 1 rfl
  have s1 := h 1 2 rfl
  have s2 := h 2 3 rfl
  have s3 := h 3 4 rfl
  have s4 := h 4 0 rfl
  fin_cases a <;> fin_cases b <;> simp_all

/-- If the only extra core label is that of a clock, every core vertex of role 1, 2 or 3 is
on its base label. -/
theorem lab_of {i : Fin B} {t : ℕ} (ht : t ≤ S.c.m) (iK : i < S.K) (pw : S.c.P t (wv i))
    (ext : ∀ x, S.Core x → S.c.P t x → S.c.l t x ∉ S.base t → S.c.l t x = S.c.l t (wv i))
    {x : V B A J} (hx : S.Core x) (px : S.c.P t x) (hr : x.2.role ≠ .four) :
    S.c.l t x = S.c.l t (S.rep x.2.role) := by
  by_cases m : S.c.l t x ∈ S.base t
  · exact S.base_of_role ht px (S.core_lt hx) m
  · exact absurd (ext x hx px m) (S.roles ht px pw (S.core_lt hx) iK hr)

/-- Then no cycle is partially present. -/
theorem closed_of {i : Fin B} {t : ℕ} (ht : t ≤ S.c.m) (iK : i < S.K) (pw : S.c.P t (wv i))
    (ext : ∀ x, S.Core x → S.c.P t x → S.c.l t x ∉ S.base t → S.c.l t x = S.c.l t (wv i))
    {j : Fin B} (h1 : S.I < j) (h2 : j < S.K) {a : Fin 5} (pa : S.c.P t (j, cv a)) (b : Fin 5) :
    S.c.P t (j, cv b) := by
  refine cyc_conn (fun a => S.c.P t (j, cv a)) (fun a b hab pa => ?_) pa b
  by_contra nb
  have l1 := S.lab_of ht iK pw ext (S.core_cv h1 h2 a) pa (by rw [cv_role]; decide)
  rw [cv_role] at l1
  refine S.sep' ht pa (S.pr1 ht) nb (fun iff => ?_) l1
  have := iff.mp ((adj_cv a b).mpr hab)
  change adj ((S.I, .u1) : V B A J) (j, cv b) at this
  have := (adj_early_cv h1 (v := .u1) rfl b).mp this
  exact absurd this.1 (by simp [Loc.role])

theorem exc_lab {i : Fin B} {t : ℕ} (ht : t ≤ S.c.m) (e : S.Exc i t) {x : V B A J}
    (hx : S.Core x) (px : S.c.P t x) (hr : x.2.role ≠ .four) :
    S.c.l t x = S.c.l t (S.rep x.2.role) :=
  S.lab_of ht e.2.1 e.2.2.1 e.2.2.2.1 hx px hr

theorem exc_front {i : Fin B} {t : ℕ} (ht : t ≤ S.c.m) (e : S.Exc i t) {f : Fin B}
    (hf : f.val + 1 = i.val) :
    S.c.P t (f, .f1) ∧ S.c.l t (f, .f1) = S.c.l t S.r1 ∧
    S.c.P t (f, .g) ∧ S.c.l t (f, .g) = S.c.l t S.r2 ∧
    (S.I < f → S.c.P t (f, .z1) ∧ S.c.l t (f, .z1) = S.c.l t S.r1) := by
  have fI : S.I ≤ f := by
    have := e.1; rw [Fin.lt_def] at this; rw [Fin.le_def]; omega
  have fi : f < i := by rw [Fin.lt_def]; omega
  have fK : f < S.K := fi.trans e.2.1
  obtain ⟨g1, g2⟩ := e.2.2.2.2.1 f fI fi
  refine ⟨g1.1, ?_, g2.1, ?_, fun h => ⟨(g1.2 h).2, ?_⟩⟩
  · exact S.exc_lab ht e (S.core_f1 fI fK) g1.1 (by simp [Loc.role])
  · exact S.exc_lab ht e (S.core_g fI fK) g2.1 (by simp [Loc.role])
  · exact S.exc_lab ht e (S.core_cv h fK 1) (g1.2 h).2 (by simp [Loc.role])

theorem three_lt (S : Setting B A J) {t : ℕ} (ht : t ≤ S.c.m) (hc : (S.coreLabs t).card ≤ 5)
    {a b : Label} (ha : a ∈ S.coreLabs t) (hb : b ∈ S.coreLabs t) (na : a ∉ S.base t)
    (nb : b ∉ S.base t) : a = b := by
  by_contra ne
  have sub : insert a (insert b (S.base t)) ⊆ S.coreLabs t := by
    intro c hc'
    simp only [Finset.mem_insert] at hc'
    rcases hc' with rfl | rfl | hc'
    · exact ha
    · exact hb
    · exact S.base_sub ht hc'
  have card : (insert a (insert b (S.base t))).card = 6 := by
    rw [Finset.card_insert_of_notMem (by simp [ne, na]), Finset.card_insert_of_notMem nb,
      S.base_card ht]
  have := Finset.card_le_card sub
  omega

/-- Two different clocks are told apart by a missing `z¹`. -/
theorem clocks_ne {t : ℕ} (ht : t ≤ S.c.m) {i i' : Fin B} (hne : i ≠ i')
    (pi : S.c.P t (wv i)) (pi' : S.c.P t (wv i')) (nz : ¬ S.c.P t (i, .z1)) :
    S.c.l t (wv i) ≠ S.c.l t (wv i') := by
  refine S.sep' ht pi pi' nz fun iff => ?_
  have h1 : ¬ adj (wv i : V B A J) (i, .z1) := by
    simp [wv, adj_same, Loc.inside, Loc.ticks]
  have h2 : adj (wv i' : V B A J) (i, .z1) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact (adj_later h (v := .z1) rfl).mpr rfl
    · exact (adj_earlier h rfl).mpr rfl
  exact h1 (iff.mpr h2)

theorem exc_of_card {t : ℕ} (ht : t ≤ S.c.m) (hc : (S.coreLabs t).card ≤ 5) :
    ∃ i, S.Exc i t := by
  obtain ⟨x1, c1, p1, n1, d1⟩ := S.walk t ht S.G1 .f1 .z1 (.inl rfl) (.inl rfl)
    (fun _ => Iff.rfl) (S.G1_I ht) (fun j h1 h2 pu nv => S.stop_z ht h1 h2 pu nv)
  obtain ⟨x2, c2, p2, n2, d2⟩ := S.walk t ht S.G2 .g .h (.inr rfl) (.inr rfl)
    (fun _ => Iff.rfl) (S.G2_I ht) (fun j h1 h2 pu nv => S.stop_h ht h1 h2 pu nv)
  have e12 := S.three_lt ht hc (S.mem_coreLabs c1 p1) (S.mem_coreLabs c2 p2) n1 n2
  have r12 : x1.2.role = x2.2.role := by
    by_contra n
    exact S.roles ht p1 p2 (S.core_lt c1) (S.core_lt c2) n e12
  rcases d1 with hr1 | ⟨i, rfl, iI, iK, nz, w1⟩
  · exfalso
    rcases d2 with hr2 | ⟨i', rfl, -, -, -, -⟩
    · rcases hr1 with h | h <;> rcases hr2 with h' | h' <;> rw [h, h'] at r12 <;>
        simp [Loc.role] at r12
    · rw [wv_role] at r12
      rcases hr1 with h | h <;> rw [h] at r12 <;> simp [Loc.role] at r12
  rcases d2 with hr2 | ⟨i', rfl, -, -, nh, w2⟩
  · exfalso
    rw [wv_role] at r12
    rcases hr2 with h | h <;> rw [h] at r12 <;> simp [Loc.role] at r12
  have ii : i = i' := by
    by_contra n
    exact S.clocks_ne ht n p1 p2 nz e12
  subst ii
  have ext : ∀ x, S.Core x → S.c.P t x → S.c.l t x ∉ S.base t →
      S.c.l t x = S.c.l t (wv i) := fun x hx px nx =>
    S.three_lt ht hc (S.mem_coreLabs hx px) (S.mem_coreLabs c1 p1) nx n1
  refine ⟨i, iI, iK, p1, ext, fun j h1 h2 => ⟨w1 j h1 h2, w2 j h1 h2⟩, fun a pa => ?_, nh, n1⟩
  -- the cycle of block `i` is wholly absent, as `z¹` is
  exact nz (S.closed_of ht iK p1 ext iI iK pa 1)

end Setting

end Lax334601Proofs.CW7.Ordinary
