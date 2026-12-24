import Lax334601Proofs.Ordinary.Core

/-!
Lemma exception: some selected block has all its chosen red–blue edges completed at unions
with at least six old core labels.
-/

namespace Lax334601Proofs.CW7.Ordinary

set_option autoImplicit false

open Vertex

variable {B : ℕ} {A : Board} {J : Jobs}

/-! ## Plain vertices: bodies and jobs of the prescribed copy -/

def _root_.Lax334601Proofs.CW7.Vertex.isWall : Vertex A J → Bool
  | .wall _ => true
  | _ => false

def Loc.plain (v : Loc A J) : Prop := ∃ x : Vertex A J, v = .hv x ∧ x.isWall = false

theorem readsOf_ne4 : ∀ c : Color, c ≠ 4 → ∀ r, readsOf c r = true → r = .four := by decide

theorem roleOf_ne4 : ∀ c : Color, c ≠ 4 → roleOf c ≠ .four := by decide

theorem out_ne4 : ∀ {x : Vertex A J}, x.isWall = false → x.output ≠ 4
  | .body x, _ => by
      simp only [output]
      split_ifs <;> simp only [auxPaint, paint] <;> split_ifs <;> decide
  | .job v, _ => by
      simp only [output]
      cases J.col v with
      | none => decide
      | some b => simp only [Option.elim, paint]; split_ifs <;> decide

theorem plain_reads {v : Loc A J} (hv : v.plain) {r : Role} (h : v.reads r = true) :
    r = .four := by
  obtain ⟨x, rfl, hx⟩ := hv
  exact readsOf_ne4 _ (out_ne4 hx) r h

theorem plain_role {v : Loc A J} (hv : v.plain) : v.role ≠ .four := by
  obtain ⟨x, rfl, hx⟩ := hv
  exact roleOf_ne4 _ (out_ne4 hx)

theorem plain_front {v : Loc A J} (hv : v.plain) : v.front = false := by
  obtain ⟨x, rfl, -⟩ := hv; rfl

/-- Core kinds inside a block. -/
def Loc.local (w : Loc A J) : Prop := (∃ a, w = cv a) ∨ w = .h ∨ w = .g

theorem local_reads {w : Loc A J} (hw : w.local) {r : Role} (h : w.reads r = true) :
    r = .four := by
  rcases hw with ⟨a, rfl⟩ | rfl | rfl
  · fin_cases a <;> cases r <;> simp_all [cv, Loc.reads]
  · cases r <;> simp_all [Loc.reads]
  · cases r <;> simp_all [Loc.reads]

theorem local_inside {w v : Loc A J} (hw : w.local) (hv : v.plain) :
    ¬ Loc.inside w v ∧ ¬ Loc.inside v w := by
  obtain ⟨x, rfl, hx⟩ := hv
  rcases hw with ⟨a, rfl⟩ | rfl | rfl
  · fin_cases a <;> cases x <;> simp_all [cv, Loc.inside, Vertex.isWall]
  · cases x <;> simp_all [Loc.inside, Vertex.isWall]
  · cases x <;> simp_all [Loc.inside, Vertex.isWall]

namespace Setting

variable (S : Setting B A J)

theorem core_cases {v : V B A J} (h : S.Core v) :
    v.1 = S.I ∨ (S.I < v.1 ∧ v.1 < S.K ∧ ((∃ w, v.2 = .hv (.wall w)) ∨ v.2.local)) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | ⟨h1, h2, h3⟩
  any_goals exact .inl rfl
  refine .inr ⟨h1, h2, ?_⟩
  rcases h3 with h3 | h3 | h3 | h3
  · exact .inl h3
  · exact .inr (.inl h3)
  · exact .inr (.inr (.inl h3))
  · exact .inr (.inr (.inr h3))

/-- Core vertices of roles 1, 2, 3 have no neighbors among plain vertices after `I`. -/
theorem core_plain {v x : V B A J} (hv : S.Core v) (hr : v.2.role ≠ .four) (hx : x.2.plain)
    (hI : S.I < x.1) : ¬ adj v x ∧ ¬ adj x v := by
  obtain ⟨i, w⟩ := v
  obtain ⟨j, u⟩ := x
  rcases lt_trichotomy i j with c | rfl | c
  · rw [adj_lt c, adj_gt c]
    exact ⟨fun h => hr (plain_reads hx h.1), fun h => hr (plain_reads hx h.1)⟩
  · rcases S.core_cases hv with e | ⟨-, -, ⟨w', e⟩ | hl⟩
    · exact absurd (e ▸ hI) (lt_irrefl _)
    · exact absurd (by simp only at e; rw [e]; rfl) hr
    · rw [adj_same, adj_same]; exact local_inside hl hx
  · rcases S.core_cases hv with e | ⟨-, -, ⟨w', e⟩ | hl⟩
    · simp only at e; exact absurd (e ▸ c) (not_lt.mpr hI.le)
    · exact absurd (by simp only at e; rw [e]; rfl) hr
    · rw [adj_gt c, adj_lt c]
      exact ⟨fun h => plain_role hx (local_reads hl h.1),
        fun h => plain_role hx (local_reads hl h.1)⟩

theorem r4_rep {r : Role} (hr : r ≠ .four) : ¬ adj S.r4 (S.rep r) := by
  cases r
  · exact u4_u1
  · change ¬ adj ((S.I, .u4) : V B A J) (S.I, .u2); rw [adj_same]; simp [Loc.inside, Loc.cyc]
  · exact probe_isolated'
  · exact absurd rfl hr

theorem same_role {t : ℕ} (ht : t ≤ S.c.m) {x y : V B A J} (hx : S.c.P t x) (hy : S.c.P t y)
    (bx : x.1 < S.K) (bY : y.1 < S.K) (e : S.c.l t x = S.c.l t y) : x.2.role = y.2.role := by
  by_contra n
  exact S.roles ht hx hy bx bY n e

theorem base_succ {t : ℕ} (ht : t < S.c.m) {q : V B A J} (hq : S.c.Q t q) :
    S.base (t + 1) = S.base t := by
  simp only [base, S.c.kept ht hq (S.pr1 ht.le), S.c.kept ht hq (S.pr2 ht.le),
    S.c.kept ht hq (S.pr3 ht.le), S.c.kept ht hq (S.pr4 ht.le)]

theorem mem_coreLabs_iff {t : ℕ} {c : Label} :
    c ∈ S.coreLabs t ↔ ∃ x, S.Core x ∧ S.c.P t x ∧ S.c.l t x = c := by
  simp [coreLabs]

/-- A vertex arriving next to `r₄` is on no base label. -/
theorem arr_extra {t : ℕ} (ht : t < S.c.m) {y : V B A J} (hy : S.c.Q t y) (e : adj S.r4 y) :
    S.c.l (t + 1) y ∉ S.base t := by
  rw [← S.base_succ ht hy]
  intro m
  have hy' := S.c.new_succ ht hy
  simp only [base, Finset.mem_insert, Finset.mem_singleton] at m
  have ne := S.c.cross_ne ht (S.pr4 ht.le) hy e
  have j : ∀ r : Role, S.c.l (t + 1) y = S.c.l (t + 1) (S.rep r) → r = .four := by
    intro r eq
    by_contra hr
    exact S.r4_rep hr (S.c.join ht (S.pr4 ht.le) hy e (S.pr4 (by omega)) (S.prep (by omega) r)
      rfl eq.symm)
  rcases m with m | m | m | m
  · exact absurd (j .one m) (by decide)
  · exact absurd (j .two m) (by decide)
  · exact absurd (j .three m) (by decide)
  · exact ne m.symm

/-- Across a crossing edge between plain vertices no label contains an old core vertex. -/
theorem cross_free {t : ℕ} (ht : t < S.c.m) {x y : V B A J} (hx : S.c.P t x) (hy : S.c.Q t y)
    (e : adj x y) (sym : ∀ a b : V B A J, adj a b → adj b a) (px : x.2.plain) (py : y.2.plain)
    (Ix : S.I < x.1) (xK : x.1 < S.K) (Iy : S.I < y.1) (yK : y.1 < S.K) :
    S.c.l (t + 1) x ∉ S.coreLabs t ∧ S.c.l (t + 1) y ∉ S.coreLabs t := by
  have ht' : t + 1 ≤ S.c.m := ht
  have hx' := S.c.old_succ ht hx
  have hy' := S.c.new_succ ht hy
  constructor
  · rw [S.mem_coreLabs_iff]
    rintro ⟨v, cv', pv, ev⟩
    rw [← S.c.kept ht hy pv] at ev
    have pv' := S.c.old_succ ht pv
    have rv := S.same_role ht' pv' hx' (S.core_lt cv') xK ev
    have := S.c.join ht hx hy e pv' hy' ev rfl
    exact (S.core_plain cv' (rv ▸ plain_role px) py Iy).1 this
  · rw [S.mem_coreLabs_iff]
    rintro ⟨v, cv', pv, ev⟩
    rw [← S.c.kept ht hy pv] at ev
    have pv' := S.c.old_succ ht pv
    have rv := S.same_role ht' pv' hy' (S.core_lt cv') yK ev
    have := S.c.join ht hx hy e hx' pv' rfl ev
    exact (S.core_plain cv' (rv ▸ plain_role py) px Ix).1 (sym _ _ this)

theorem card_labels (s : Finset Label) : s.card ≤ 7 := by
  simpa using Finset.card_le_univ s

/-- Two labels outside a set of `k` labels leave room only if `k ≤ 5`. -/
theorem two_out {s : Finset Label} {a b : Label} (ha : a ∉ s) (hb : b ∉ s) (ab : a ≠ b) :
    s.card ≤ 5 := by
  have := card_labels (insert a (insert b s))
  rw [Finset.card_insert_of_notMem (by simp [ab, ha]), Finset.card_insert_of_notMem hb] at this
  omega

theorem cover {s : Finset Label} {a b : Label} (ha : a ∉ s) (hb : b ∉ s) (ab : a ≠ b)
    (hs : 5 ≤ s.card) (c : Label) : c ∈ s ∨ c = a ∨ c = b := by
  have e : insert a (insert b s) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [ab, ha]), Finset.card_insert_of_notMem hb]
    have := two_out ha hb ab
    simp only [Fintype.card_fin]; omega
  have : c ∈ insert a (insert b s) := e ▸ Finset.mem_univ c
  simp only [Finset.mem_insert] at this
  tauto

/-- At an exceptional point the core labels are the four base labels and the clock label. -/
theorem exc_core {i : Fin B} {t : ℕ} (ht : t ≤ S.c.m) (e : S.Exc i t) :
    S.coreLabs t = insert (S.c.l t (wv i)) (S.base t) := by
  apply le_antisymm
  · intro c hc
    obtain ⟨x, hx, px, rfl⟩ := S.mem_coreLabs_iff.mp hc
    by_cases m : S.c.l t x ∈ S.base t
    · exact Finset.mem_insert_of_mem m
    · rw [e.2.2.2.1 x hx px m]; exact Finset.mem_insert_self _ _
  · intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact S.mem_coreLabs (S.core_wv e.1 e.2.1) e.2.2.1
    · exact S.base_sub ht hc

theorem exc_card {i : Fin B} {t : ℕ} (ht : t ≤ S.c.m) (e : S.Exc i t) :
    (S.coreLabs t).card = 5 := by
  rw [S.exc_core ht e, Finset.card_insert_of_notMem e.2.2.2.2.2.2.2, S.base_card ht]

end Setting

/-! ## Chosen red–blue edges -/

/-- A red–blue edge of the jobs. -/
structure Pair (J : Jobs) where
  r : J.V
  b : J.V
  cr : J.col r = some false
  cb : J.col b = some true
  e : J.edge r b

namespace Pair

variable (p : Pair J)

def red (j : Fin B) : V B A J := (j, .hv (.job p.r))
def blue (j : Fin B) : V B A J := (j, .hv (.job p.b))

@[simp] theorem red_role (j : Fin B) : (p.red (A := A) j).2.role = .one := by
  show roleOf ((J.col p.r).elim 5 paint) = _
  rw [p.cr]; rfl

@[simp] theorem blue_role (j : Fin B) : (p.blue (A := A) j).2.role = .two := by
  show roleOf ((J.col p.b).elim 5 paint) = _
  rw [p.cb]; rfl

theorem red_reads (j : Fin B) (r : Role) : (p.red (A := A) j).2.reads r = true ↔ r = .four := by
  show readsOf ((J.col p.r).elim 5 paint) r = true ↔ _
  rw [p.cr]; cases r <;> decide

theorem blue_reads (j : Fin B) (r : Role) :
    (p.blue (A := A) j).2.reads r = true ↔ r = .four := by
  show readsOf ((J.col p.b).elim 5 paint) r = true ↔ _
  rw [p.cb]; cases r <;> decide

theorem red_plain (j : Fin B) : (p.red (A := A) j).2.plain := ⟨_, rfl, rfl⟩
theorem blue_plain (j : Fin B) : (p.blue (A := A) j).2.plain := ⟨_, rfl, rfl⟩

theorem adj_rb (j : Fin B) : adj (p.red (A := A) j) (p.blue j) := adj_same.mpr p.e

end Pair

namespace Setting

variable (S : Setting B A J)

theorem r4_red (p : Pair J) {j : Fin B} (h : S.I < j) : adj S.r4 (p.red j) := by
  change adj ((S.I, .u4) : V B A J) (j, _)
  rw [adj_earlier h rfl]; exact (p.red_reads j _).mpr rfl

theorem r4_blue (p : Pair J) {j : Fin B} (h : S.I < j) : adj S.r4 (p.blue j) := by
  change adj ((S.I, .u4) : V B A J) (j, _)
  rw [adj_earlier h rfl]; exact (p.blue_reads j _).mpr rfl

/-- The step at which both ends of an edge become present. -/
def Comp (x y : V B A J) (t : ℕ) : Prop :=
  t < S.c.m ∧ ¬ (S.c.P t x ∧ S.c.P t y) ∧ S.c.P (t + 1) x ∧ S.c.P (t + 1) y

theorem comp_exists {x y : V B A J} (h0 : ¬ S.c.P 0 x) (hx : S.c.P S.c.m x)
    (hy : S.c.P S.c.m y) : ∃ t, S.Comp x y t := by
  classical
  have ex : ∃ n, S.c.P n x ∧ S.c.P n y ∧ n ≤ S.c.m := ⟨_, hx, hy, le_rfl⟩
  set n := Nat.find ex with hn
  have spec := Nat.find_spec ex
  rw [← hn] at spec
  have n0 : n ≠ 0 := fun e => h0 (e ▸ spec.1)
  refine ⟨n - 1, by omega, fun ⟨a, b⟩ => ?_, by rw [Nat.sub_add_cancel (by omega)]; exact spec.1,
    by rw [Nat.sub_add_cancel (by omega)]; exact spec.2.1⟩
  have := Nat.find_min ex (show n - 1 < Nat.find ex by omega)
  exact this ⟨a, b, by omega⟩

/-- The labels at an exceptional completion of a chosen edge. -/
theorem exc_comp (sym : ∀ a b : V B A J, adj a b → adj b a) (p : Pair J) {j : Fin B}
    (hIj : S.I < j) (hjK : j < S.K) {t : ℕ} (hc : S.Comp (p.red j) (p.blue j) t)
    (card : (S.coreLabs t).card ≤ 5) :
    ∃ i, S.Exc i t ∧ S.c.l (t + 1) (p.red j) ∉ S.coreLabs t ∧
      S.c.l (t + 1) (p.blue j) ∉ S.coreLabs t ∧
      S.c.l (t + 1) (p.red j) ≠ S.c.l (t + 1) (p.blue j) := by
  obtain ⟨ht, nb, pr, pb⟩ := hc
  have ht' : t + 1 ≤ S.c.m := ht
  obtain ⟨i, e⟩ := S.exc_of_card ht.le card
  have ne : S.c.l (t + 1) (p.red j) ≠ S.c.l (t + 1) (p.blue j) :=
    S.roles ht' pr pb hjK hjK (by simp)
  refine ⟨i, e, ?_⟩
  rcases S.c.arrive ht pr with or | qr <;> rcases S.c.arrive ht pb with ob | qb
  · exact absurd ⟨or, ob⟩ nb
  · have := S.cross_free ht or qb (p.adj_rb j) sym (p.red_plain j) (p.blue_plain j) hIj hjK
      hIj hjK
    exact ⟨this.1, this.2, ne⟩
  · have := S.cross_free ht ob qr (sym _ _ (p.adj_rb j)) sym (p.blue_plain j) (p.red_plain j)
      hIj hjK hIj hjK
    exact ⟨this.2, this.1, ne⟩
  · have off : ∀ y : V B A J, S.c.Q t y → adj S.r4 y → y.2.role ≠ .four → y.1 < S.K →
        S.c.l (t + 1) y ∉ S.coreLabs t := by
      intro y qy ry roy yK m
      rw [S.exc_core ht.le e] at m
      rcases Finset.mem_insert.mp m with m | m
      · rw [← S.c.kept ht qy e.2.2.1] at m
        exact S.roles ht' (S.c.new_succ ht qy) (S.c.old_succ ht e.2.2.1) yK e.2.1
          (by rw [wv_role]; exact roy) m
      · exact S.arr_extra ht qy ry m
    exact ⟨off _ qr (S.r4_red p hIj) (by simp) hjK, off _ qb (S.r4_blue p hIj) (by simp) hjK, ne⟩

/-- Every label at an exceptional completion. -/
theorem exc_cover (sym : ∀ a b : V B A J, adj a b → adj b a) (p : Pair J) {j : Fin B}
    (hIj : S.I < j) (hjK : j < S.K) {t : ℕ} (hc : S.Comp (p.red j) (p.blue j) t)
    (card : (S.coreLabs t).card ≤ 5) :
    ∃ i, S.Exc i t ∧ ∀ c : Label, c ∈ S.base t ∨ c = S.c.l t (wv i) ∨
      c = S.c.l (t + 1) (p.red j) ∨ c = S.c.l (t + 1) (p.blue j) := by
  obtain ⟨i, e, h1, h2, h3⟩ := S.exc_comp sym p hIj hjK hc card
  refine ⟨i, e, fun c => ?_⟩
  have c5 := S.exc_card hc.1.le e
  rcases cover h1 h2 h3 (by omega) c with m | m | m
  · rw [S.exc_core hc.1.le e] at m
    rcases Finset.mem_insert.mp m with m | m
    · exact .inr (.inl m)
    · exact .inl m
  · exact .inr (.inr (.inl m))
  · exact .inr (.inr (.inr m))

/-- At an exceptional completion every present probe of a block before `K` shares with `r₃`. -/
theorem exc_probe (sym : ∀ a b : V B A J, adj a b → adj b a) (p : Pair J) {j : Fin B}
    (hIj : S.I < j) (hjK : j < S.K) {t : ℕ} (hc : S.Comp (p.red j) (p.blue j) t)
    (card : (S.coreLabs t).card ≤ 5) {k : Fin B} (hk : k < S.K) {q : Fin 7}
    (hq : S.c.P (t + 1) (k, .probe q)) : S.c.l (t + 1) (k, .probe q) = S.c.l (t + 1) S.r3 := by
  obtain ⟨i, e, cov⟩ := S.exc_cover sym p hIj hjK hc card
  have ht := hc.1
  have ht' : t + 1 ≤ S.c.m := ht
  have qr := hc.2.2.1
  have role : ∀ y : V B A J, S.c.P (t + 1) y → y.1 < S.K →
      S.c.l (t + 1) (k, .probe q) = S.c.l (t + 1) y → y.2.role = .three := fun y hy yK eq =>
    (S.same_role ht' hq hy hk yK eq).symm
  -- a union step: some vertex arrives
  obtain ⟨y0, qy0⟩ : ∃ y, S.c.Q t y := by
    rcases S.c.arrive ht qr with o | q'
    · rcases S.c.arrive ht hc.2.2.2 with o' | q''
      · exact absurd ⟨o, o'⟩ hc.2.1
      · exact ⟨_, q''⟩
    · exact ⟨_, q'⟩
  rcases cov (S.c.l (t + 1) (k, .probe q)) with m | m | m | m
  · rw [← S.base_succ ht qy0] at m
    have := S.base_of_role ht' hq hk m
    exact this
  · rw [← S.c.kept ht qy0 e.2.2.1] at m
    exact absurd (role _ (S.c.old_succ ht e.2.2.1) e.2.1 m) (by rw [wv_role]; decide)
  · exact absurd (role _ qr hjK m) (by simp)
  · exact absurd (role _ hc.2.2.2 hjK m) (by simp)

end Setting

namespace Setting

variable (S : Setting B A J)

theorem comp_union {x y : V B A J} {t : ℕ} (h : S.Comp x y t) : ∃ q, S.c.Q t q := by
  rcases S.c.arrive h.1 h.2.2.1 with o | q
  · rcases S.c.arrive h.1 h.2.2.2 with o' | q'
    · exact absurd ⟨o, o'⟩ h.2.1
    · exact ⟨_, q'⟩
  · exact ⟨_, q⟩

theorem probeReads_two (r : Role) : probeReads 2 r = true ↔ r = .one ∨ r = .two := by
  cases r <;> decide

theorem pp_reads (r : Role) : (Loc.probe 2 : Loc A J).reads r = true ↔ r = .one ∨ r = .two :=
  probeReads_two r

theorem r1_pp {j : Fin B} (h : S.I < j) : adj S.r1 ((j, .probe 2) : V B A J) := by
  change adj ((S.I, .u1) : V B A J) (j, .probe 2)
  rw [adj_earlier h rfl]; exact (probeReads_two .one).mpr (.inl rfl)

theorem r3_misses {x : V B A J} (hI : S.I < x.1) (h : ∀ r, x.2.reads r = true → r = .four) :
    ¬ adj S.r3 x := by
  obtain ⟨j, w⟩ := x
  change ¬ adj ((S.I, .probe 0) : V B A J) (j, w)
  rw [adj_earlier hI rfl]
  intro e
  exact absurd (h _ e) (show Role.three ≠ Role.four by decide)

/-- **Lemma exception.** -/
theorem exception (sA : A.Symm) (sJ : J.Symm) {X : Type} (pr : X → Pair J)
    (Sel : Finset (Fin B)) (hSel : 4 ≤ Sel.card)
    (hs : ∀ s ∈ Sel, Absent (S.c.P 0) s ∧ Full (S.c.P S.c.m) s ∧ S.I < s ∧ s < S.K) :
    ∃ s ∈ Sel, ∀ a t, S.Comp ((pr a).red s) ((pr a).blue s) t → 6 ≤ (S.coreLabs t).card := by
  classical
  have sym : ∀ a b : V B A J, adj a b → adj b a := fun a b h => adj_symm sA sJ h
  by_contra hn
  push Not at hn
  let EC : ℕ → Prop := fun t =>
    ∃ s ∈ Sel, ∃ a, S.Comp ((pr a).red s) ((pr a).blue s) t ∧ (S.coreLabs t).card < 6
  have hEC : ∀ s ∈ Sel, ∃ a t, S.Comp ((pr a).red s) ((pr a).blue s) t ∧ EC t := by
    intro s ms
    obtain ⟨a, t, h1, h2⟩ := hn s ms
    exact ⟨a, t, h1, s, ms, a, h1, h2⟩
  obtain ⟨s0, hs0⟩ : Sel.Nonempty := Finset.card_pos.mp (by omega)
  have ex : ∃ t, EC t := by
    obtain ⟨a, t, -, h⟩ := hEC s0 hs0
    exact ⟨t, h⟩
  have bnd : ∀ t, EC t → t ≤ S.c.m := fun t ⟨_, _, _, h, _⟩ => h.1.le
  set t1 := Nat.find ex with ht1
  obtain ⟨s1, ms1, a1, c1, k1⟩ : EC t1 := Nat.find_spec ex
  have first : ∀ t, EC t → t1 ≤ t := fun t h => Nat.find_min' ex h
  set t2 := Nat.findGreatest EC S.c.m with ht2
  have last : ∀ t, EC t → t ≤ t2 := fun t h => Nat.le_findGreatest (bnd t h) h
  obtain ⟨s2, ms2, a2, c2, k2⟩ : EC t2 :=
    Nat.findGreatest_spec (P := EC) (bnd t1 ⟨s1, ms1, a1, c1, k1⟩) ⟨s1, ms1, a1, c1, k1⟩
  have t12 : t1 ≤ t2 := last t1 ⟨s1, ms1, a1, c1, k1⟩
  -- the index of the first exceptional completion
  have ht1m : t1 ≤ S.c.m := c1.1.le
  obtain ⟨i, e1, -⟩ := S.exc_cover sym (pr a1) (hs s1 ms1).2.2.1 (hs s1 ms1).2.2.2 c1 (by omega)
  obtain ⟨f, hf, fI⟩ := S.pred_block e1.1
  have fi : f < i := by rw [Fin.lt_def]; omega
  obtain ⟨pf1, lf1, -, -, hz⟩ := S.exc_front ht1m e1 hf
  have cyc := S.cycle sA sJ e1.1 e1.2.1 hf (w := A.w) ht1m e1.2.2.1 pf1 lf1 e1.2.2.2.2.2.1
  obtain ⟨q1, hq1⟩ := S.comp_union c1
  -- blocks up to `i - 2` have no exceptional completion
  have claimA : ∀ s ∈ Sel, s.val + 2 ≤ i.val → False := by
    intro s ms hsi
    obtain ⟨-, -, sI, sK⟩ := hs s ms
    have fI' : S.I < f := by rw [Fin.lt_def] at sI ⊢; omega
    obtain ⟨pz, lz⟩ := hz fI'
    let s' : Fin B := ⟨s.val + 1, by omega⟩
    have ss' : s < s' := by rw [Fin.lt_def]; simp [s']
    have s'f : s' ≤ f := by rw [Fin.le_def]; simp [s']; omega
    have s'K : s' < S.K := s'f.trans_lt (fi.trans e1.2.1)
    have pp1 : S.c.P t1 (s', .probe 2) := by
      by_contra n
      refine S.sep' ht1m pz (S.pr1 ht1m) n (fun iff => ?_) lz
      have := iff.mpr (S.r1_pp (sI.trans ss'))
      rcases s'f.lt_or_eq with lt | eq
      · rw [adj_later lt rfl] at this
        exact Bool.false_ne_true this
      · rw [eq] at this; exact probe_isolated' this
    have l1 : S.c.l t1 (s', .probe 2) = S.c.l t1 S.r3 := by
      have := S.exc_probe sym (pr a1) (hs s1 ms1).2.2.1 (hs s1 ms1).2.2.2 c1 (by omega) s'K
        (S.c.old_succ c1.1 pp1)
      rwa [S.c.kept c1.1 hq1 pp1, S.c.kept c1.1 hq1 (S.pr3 ht1m)] at this
    have pres : ∀ x : V B A J, x.1 = s → x.2.plain → (x.2.role = .one ∨ x.2.role = .two) →
        S.c.P t1 x := by
      intro x hx px rx
      by_contra n
      refine S.sep' ht1m pp1 (S.pr3 ht1m) n (fun iff => ?_) l1
      have e' : adj ((s', .probe 2) : V B A J) x := by
        obtain ⟨xs, xv⟩ := x
        simp only at hx; subst hx
        rw [adj_later ss' (plain_front px)]; exact (pp_reads _).mpr rx
      exact S.r3_misses (by rw [hx]; exact sI) (fun r h => plain_reads px h) (iff.mp e')
    obtain ⟨a, t, cs, ks⟩ := hEC s ms
    have le1 := first t ks
    exact cs.2.1 ⟨S.c.mono le1 cs.1.le (pres _ rfl ((pr a).red_plain s) (.inl (by simp))),
      S.c.mono le1 cs.1.le (pres _ rfl ((pr a).blue_plain s) (.inr (by simp)))⟩
  -- at most one block after `i` has an exceptional completion
  have t2m : t2 < S.c.m := c2.1
  have ht2' : t2 + 1 ≤ S.c.m := t2m
  obtain ⟨i2, e2, cov2⟩ :=
    S.exc_cover sym (pr a2) (hs s2 ms2).2.2.1 (hs s2 ms2).2.2.2 c2 (by omega)
  obtain ⟨q2, hq2⟩ := S.comp_union c2
  have cyc2 := cyc (t2 + 1) (by omega) ht2'
  have absP : ∀ j : Fin B, i < j → j < S.K → ¬ S.c.P (t2 + 1) (j, .probe 2) := by
    intro j ij jK pj
    have lj := S.exc_probe sym (pr a2) (hs s2 ms2).2.2.1 (hs s2 ms2).2.2.2 c2 (by omega) jK pj
    obtain ⟨a, na⟩ : ∃ a, ¬ S.c.P (t2 + 1) (i, cv a) := by
      by_contra h
      push Not at h
      have : S.cyc i (t2 + 1) = Finset.univ := by
        ext a; simp [mem_cyc, h a]
      rw [this] at cyc2
      simp at cyc2
    refine S.sep' ht2' pj (S.pr3 ht2') na (fun iff => ?_) lj
    have : adj ((j, .probe 2) : V B A J) (i, cv a) := by
      rw [adj_later' ij rfl, cv_role]; exact (pp_reads _).mpr (.inl rfl)
    exact S.r3_misses (show S.I < i from e1.1) (fun r h => local_reads (.inl ⟨a, rfl⟩) h)
      (iff.mp this)
  have redlab : ∀ s ∈ Sel, i < s → ∀ a t, S.Comp ((pr a).red s) ((pr a).blue s) t → t ≤ t2 →
      S.c.l (t2 + 1) ((pr a).red s) = S.c.l (t2 + 1) ((pr a2).red s2) := by
    intro s ms is a t cs tt2
    obtain ⟨-, -, sI, sK⟩ := hs s ms
    have pr' : S.c.P (t2 + 1) ((pr a).red s) := S.c.mono (by omega) ht2' cs.2.2.1
    rcases cov2 (S.c.l (t2 + 1) ((pr a).red s)) with m | m | m | m
    · exfalso
      rw [← S.base_succ t2m hq2] at m
      have := S.base_of_role ht2' pr' sK m
      rw [Pair.red_role] at this
      refine S.sep' ht2' pr' (S.pr1 ht2') (absP s is sK) (fun iff => ?_) this
      exact probe_isolated' (iff.mpr (S.r1_pp sI))
    · rw [← S.c.kept t2m hq2 e2.2.2.1] at m
      exact absurd (S.same_role ht2' pr' (S.c.old_succ t2m e2.2.2.1) sK e2.2.1 m)
        (by rw [wv_role]; simp)
    · exact m
    · exact absurd (S.same_role ht2' pr' c2.2.2.2 sK (hs s2 ms2).2.2.2 m) (by simp)
  have claimB : ∀ s ∈ Sel, ∀ s' ∈ Sel, i < s → s < s' → False := by
    intro s ms s' ms' is ss'
    obtain ⟨a, t, cs, ks⟩ := hEC s ms
    obtain ⟨a', t', cs', ks'⟩ := hEC s' ms'
    have l := redlab s ms is a t cs (last t ks)
    have l' := redlab s' ms' (is.trans ss') a' t' cs' (last t' ks')
    have p1 : S.c.P (t2 + 1) ((pr a).red s) := S.c.mono (by have := last t ks; omega) ht2' cs.2.2.1
    have p2 : S.c.P (t2 + 1) ((pr a').red s') :=
      S.c.mono (by have := last t' ks'; omega) ht2' cs'.2.2.1
    refine S.sep' ht2' p1 p2 (absP s' (is.trans ss') (hs s' ms').2.2.2) (fun iff => ?_)
      (l.trans l'.symm)
    have : adj ((pr a).red s) ((s', .probe 2) : V B A J) := by
      change adj ((s, _) : V B A J) (s', _)
      rw [adj_earlier ss' rfl]
      exact (pp_reads _).mpr (.inl ((pr a).red_role s))
    exact probe_isolated' (iff.mp this)
  have sub : Sel ⊆ {f, i} ∪ Sel.filter (fun s => i < s) := by
    intro s ms
    by_cases is : i < s
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ms, is⟩)
    · apply Finset.mem_union_left
      have h1 : ¬ (s.val + 2 ≤ i.val) := fun h => claimA s ms h
      have : s.val ≤ i.val := by rw [Fin.lt_def] at is; omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases (show s.val = f.val ∨ s.val = i.val by omega) with h | h
      · exact .inl (Fin.ext h)
      · exact .inr (Fin.ext h)
  have one : (Sel.filter (fun s => i < s)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro s hs' s' hs''
    simp only [Finset.mem_filter] at hs' hs''
    by_contra n
    rcases lt_or_gt_of_ne n with c | c
    · exact claimB s hs'.1 s' hs''.1 hs'.2 c
    · exact claimB s' hs''.1 s hs'.1 hs''.2 c
  have := Finset.card_le_card sub
  have := Finset.card_union_le ({f, i} : Finset (Fin B)) (Sel.filter (fun s => i < s))
  have := Finset.card_le_two (a := f) (b := i)
  omega

end Setting

end Lax334601Proofs.CW7.Ordinary
