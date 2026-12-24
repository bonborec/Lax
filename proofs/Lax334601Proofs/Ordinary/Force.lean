import Lax334601Proofs.Ordinary.Exception

/-!
Lemma force: a chosen edge completed at a union with at least six old core labels brings in
the whole clock and background of its block, together with its item, on the prescribed output
labels.
-/

namespace Lax334601Proofs.CW7.Ordinary

set_option autoImplicit false

open Vertex

variable {B : ℕ} {A : Board} {J : Jobs}

/-- The ends of a chosen edge see every clock vertex. -/
theorem ends_wall (p : Pair J) (j k : Fin B) (w : A.W) :
    adj (p.red j) ((k, .hv (.wall w)) : V B A J) ∧ adj (p.blue j) ((k, .hv (.wall w)) : V B A J) := by
  change adj ((j, .hv (.job p.r)) : V B A J) _ ∧ adj ((j, .hv (.job p.b)) : V B A J) _
  rcases lt_trichotomy j k with c | rfl | c
  · rw [adj_earlier c rfl, adj_earlier c rfl]
    constructor
    · show readsOf 4 (roleOf ((J.col p.r).elim 5 paint)) = true
      rw [p.cr]; rfl
    · show readsOf 4 (roleOf ((J.col p.b).elim 5 paint)) = true
      rw [p.cb]; rfl
  · rw [adj_same, adj_same]
    constructor
    · show J.col p.r ≠ none
      rw [p.cr]; simp
    · show J.col p.b ≠ none
      rw [p.cb]; simp
  · rw [adj_later c rfl, adj_later c rfl]
    exact ⟨(p.red_reads j _).mpr rfl, (p.blue_reads j _).mpr rfl⟩

/-- A front misses the clock of the next block. -/
theorem front_next {K : Fin B} {i : Fin B} {w : Loc A J} (hf : w.front = true) (hi : i < K)
    (hw : adj ((i, w) : V B A J) (K, .hv (.wall A.w))) :
    ∃ k : Fin B, i < k ∧ k < K ∧ ∀ w', ¬ adj ((i, w) : V B A J) (k, .hv (.wall w')) := by
  by_cases e : i.val + 1 = K.val
  · rw [adj_lt hi] at hw
    exact absurd ⟨e.symm, hf, rfl⟩ hw.2
  · have : i.val < K.val := hi
    refine ⟨⟨i.val + 1, by omega⟩, by rw [Fin.lt_def]; simp, by rw [Fin.lt_def]; simp; omega,
      fun w' h => ?_⟩
    rw [adj_lt (by rw [Fin.lt_def]; simp)] at h
    exact h.2 ⟨rfl, hf, rfl⟩

theorem wall_indep (w0 : Loc A J) (hw : ∀ y, w0 ≠ .hv y) (i k : Fin B) (u u' : A.W) :
    adj ((i, w0) : V B A J) (k, .hv (.wall u)) ↔ adj ((i, w0) : V B A J) (k, .hv (.wall u')) := by
  cases w0 <;> first | exact absurd rfl (hw _) | exact Iff.rfl

namespace Setting

variable (S : Setting B A J)

/-- Core vertices of role four see the ends of every chosen edge after `I`. -/
theorem core_four_sees (sA : A.Symm) (sJ : J.Symm) (p : Pair J) {j : Fin B} (hj : S.I < j)
    {x : V B A J} (hx : S.Core x) (hr : x.2.role = .four) :
    adj x (p.red j) ∧ adj x (p.blue j) := by
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | ⟨-, -, ⟨w, e⟩ | ⟨a, e⟩ | e | e⟩
  · simp at hr
  · simp at hr
  · simp at hr
  · exact ⟨S.r4_red p hj, S.r4_blue p hj⟩
  · simp [Loc.role] at hr
  · simp [Loc.role] at hr
  · obtain ⟨i, v⟩ := x
    simp only at e; subst e
    have := ends_wall (A := A) p j i w
    exact ⟨adj_symm sA sJ this.1, adj_symm sA sJ this.2⟩
  · rw [e, cv_role] at hr; cases hr
  · rw [e] at hr; cases hr
  · rw [e] at hr; cases hr

/-- Core vertices of roles 1, 2, 3 do not tell clock vertices of one block apart. -/
theorem core_uniform {x : V B A J} (hx : S.Core x) (hr : x.2.role ≠ .four) (k : Fin B)
    (u u' : A.W) : adj x (k, .hv (.wall u)) ↔ adj x (k, .hv (.wall u')) := by
  obtain ⟨i, v⟩ := x
  refine wall_indep v (fun y e => ?_) i k u u'
  rcases hx with e' | e' | e' | e' | e' | e' | ⟨-, -, ⟨w, e'⟩ | ⟨a, e'⟩ | e' | e'⟩
  all_goals first
    | (simp only [Prod.ext_iff] at e'; rw [e'.2] at e; cases e)
    | (simp only at e'; subst e'; exact hr rfl)
    | (simp only at e'; rw [e'] at e; first | cases e | (fin_cases a <;> cases e))

/-- A core vertex of roles 1, 2 that sees `r₄` and the absent clock of `K` misses a whole clock
strictly inside the interval. -/
theorem clock_missed {v : V B A J} (hv : S.Core v) (hr : v.2.role ≠ .four) (h4 : adj S.r4 v)
    (hK : adj v (S.K, .hv (.wall A.w))) :
    ∃ k, S.I < k ∧ k < S.K ∧ ∀ w, ¬ adj v (k, .hv (.wall w)) := by
  have IK := S.IK
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | ⟨h1, h2, ⟨w, e⟩ | ⟨a, e⟩ | e | e⟩
  · exact absurd h4 u4_u1
  · exact absurd h4 (by
      change ¬ adj ((S.I, .u4) : V B A J) (S.I, .u2); rw [adj_same]; simp [Loc.inside, Loc.cyc])
  · exact absurd h4 probe_isolated'
  · exact absurd rfl hr
  · obtain ⟨k, h1, h2, h3⟩ := front_next (w := .f1) rfl IK hK
    exact ⟨k, h1, h2, h3⟩
  · obtain ⟨k, h1, h2, h3⟩ := front_next (w := .g) rfl IK hK
    exact ⟨k, h1, h2, h3⟩
  · obtain ⟨i, x⟩ := v; simp only at e; subst e; exact absurd rfl hr
  · obtain ⟨i, x⟩ := v
    simp only at e h1 h2; subst e
    change adj ((S.I, .u4) : V B A J) (i, cv a) at h4
    rw [adj_early_cv h1 rfl] at h4
    fin_cases a
    · exact absurd h4.2 (by decide)
    · exact ⟨i, h1, h2, fun w h => by rw [adj_same] at h; simp [cv, Loc.inside, Loc.ticks] at h⟩
    · obtain ⟨k, k1, k2, k3⟩ := front_next (w := .f1) rfl h2 hK
      exact ⟨k, h1.trans k1, k2, k3⟩
    · exact ⟨i, h1, h2, fun w h => by rw [adj_same] at h; simp [cv, Loc.inside, Loc.ticks] at h⟩
    · obtain ⟨k, k1, k2, k3⟩ := front_next (w := .f2) rfl h2 hK
      exact ⟨k, h1.trans k1, k2, k3⟩
  · obtain ⟨i, x⟩ := v
    simp only at e h1; subst e
    change adj ((S.I, .u4) : V B A J) (i, .h) at h4
    rw [adj_earlier h1 rfl] at h4
    exact (Bool.false_ne_true h4).elim
  · obtain ⟨i, x⟩ := v
    simp only at e h1 h2; subst e
    obtain ⟨k, k1, k2, k3⟩ := front_next (w := .g) rfl h2 hK
    exact ⟨k, h1.trans k1, k2, k3⟩

theorem cover7 {s : Finset Label} {a : Label} (ha : a ∉ s) (hs : 6 ≤ s.card) (c : Label) :
    c ∈ s ∨ c = a := by
  have hc := card_labels (insert a s)
  rw [Finset.card_insert_of_notMem ha] at hc
  have e : insert a s = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem ha]
    simp only [Fintype.card_fin]; omega
  have : c ∈ insert a s := e ▸ Finset.mem_univ c
  rcases Finset.mem_insert.mp this with h | h
  · exact .inr h
  · exact .inl h

/-- The six output labels at a forced union. -/
def pick (a0 a1 a2 a3 a4 a5 : Label) : Color → Label
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4
  | _ => a5

/-- **Lemma force.** -/
theorem force (sA : A.Symm) (sJ : J.Symm) (p : Pair J) {j : Fin B} (Ij : S.I < j) (jK : j < S.K)
    {t : ℕ} (hc : S.Comp (p.red j) (p.blue j) t) (six : 6 ≤ (S.coreLabs t).card) :
    (∀ w, S.c.Q t (j, .hv (.wall w))) ∧ (∀ b, S.c.Q t (j, .hv (.body b))) ∧
    S.c.Q t (p.red j) ∧
    (∀ u u', J.edge u u' → S.c.Q t (j, .hv (.job u)) → S.c.Q t (j, .hv (.job u'))) ∧
    ∃ lam : Color → Label, Function.Injective lam ∧
      ∀ x, S.c.Q t (j, .hv x) → S.c.l (t + 1) (j, .hv x) = lam x.output := by
  have sym : ∀ a b : V B A J, adj a b → adj b a := fun a b e => adj_symm sA sJ e
  obtain ⟨ht, nb0, pr, pb⟩ := hc
  have ht' : t + 1 ≤ S.c.m := ht
  have dRB : S.c.l (t + 1) (p.red j) ≠ S.c.l (t + 1) (p.blue j) :=
    S.roles ht' pr pb jK jK (by simp)
  -- both ends arrive
  obtain ⟨qr, qb⟩ : S.c.Q t (p.red j) ∧ S.c.Q t (p.blue j) := by
    rcases S.c.arrive ht pr with or | qr <;> rcases S.c.arrive ht pb with ob | qb
    · exact absurd ⟨or, ob⟩ nb0
    · have := S.cross_free ht or qb (p.adj_rb j) sym (p.red_plain j) (p.blue_plain j) Ij jK Ij jK
      have := two_out this.1 this.2 dRB; omega
    · have := S.cross_free ht ob qr (sym _ _ (p.adj_rb j)) sym (p.blue_plain j) (p.red_plain j)
        Ij jK Ij jK
      have := two_out this.2 this.1 dRB; omega
    · exact ⟨qr, qb⟩
  have nr := S.arr_extra ht qr (S.r4_red p Ij)
  have nbl := S.arr_extra ht qb (S.r4_blue p Ij)
  -- an end shares with an old core vertex
  obtain ⟨e, v, he, cv', pv, ev⟩ : ∃ e v, (e = p.red j ∨ e = p.blue j) ∧ S.Core v ∧
      S.c.P t v ∧ S.c.l (t + 1) v = S.c.l (t + 1) e := by
    by_cases mr : S.c.l (t + 1) (p.red j) ∈ S.coreLabs t
    · obtain ⟨v, cv', pv, ev⟩ := S.mem_coreLabs_iff.mp mr
      exact ⟨_, v, .inl rfl, cv', pv, by rw [S.c.kept ht qr pv]; exact ev⟩
    by_cases mb : S.c.l (t + 1) (p.blue j) ∈ S.coreLabs t
    · obtain ⟨v, cv', pv, ev⟩ := S.mem_coreLabs_iff.mp mb
      exact ⟨_, v, .inr rfl, cv', pv, by rw [S.c.kept ht qb pv]; exact ev⟩
    have := two_out mr mb dRB; omega
  have qe : S.c.Q t e := by rcases he with rfl | rfl <;> assumption
  have pe := S.c.new_succ ht qe
  have pv' := S.c.old_succ ht pv
  have eK : e.1 < S.K := by rcases he with rfl | rfl <;> exact jK
  have ae4 : adj S.r4 e := by
    rcases he with rfl | rfl
    · exact S.r4_red p Ij
    · exact S.r4_blue p Ij
  have ew : ∀ k w, adj e ((k, .hv (.wall w)) : V B A J) := fun k w => by
    rcases he with rfl | rfl
    · exact (ends_wall p j k w).1
    · exact (ends_wall p j k w).2
  have rv : v.2.role = e.2.role := S.same_role ht' pv' pe (S.core_lt cv') eK ev
  have rv4 : v.2.role ≠ .four := by rw [rv]; rcases he with rfl | rfl <;> simp
  have r4v : adj S.r4 v := S.c.join ht (S.pr4 ht.le) qe ae4 (S.pr4 ht') pv' rfl ev
  have vK : adj v (S.K, .hv (.wall A.w)) :=
    S.c.persist (t + 1) ht' pe pv' ev.symm (S.absent_K ht' _) (ew _ _)
  obtain ⟨k, Ik, kK, miss⟩ := S.clock_missed cv' rv4 r4v vK
  -- the clock of `k` arrives
  have qW : ∀ w, S.c.Q t (k, .hv (.wall w)) := by
    intro w
    have pz : S.c.P (t + 1) (k, .hv (.wall w)) := by
      by_contra n
      exact miss w (S.c.persist (t + 1) ht' pe pv' ev.symm n (ew k w))
    rcases S.c.arrive ht pz with oz | qz
    · exact absurd (sym _ _ (S.c.join ht oz qe (sym _ _ (ew k w)) pz pv' rfl ev)) (miss w)
    · exact qz
  have newW : ∀ w, S.c.l (t + 1) (k, .hv (.wall w)) ∉ S.coreLabs t := by
    intro w m
    obtain ⟨x, cx, px, ex⟩ := S.mem_coreLabs_iff.mp m
    rw [← S.c.kept ht (qW w) px] at ex
    have rx : x.2.role = .four :=
      S.same_role ht' (S.c.old_succ ht px) (S.c.new_succ ht (qW w)) (S.core_lt cx) kK ex
    have axe : adj x e := by
      rcases he with rfl | rfl
      · exact (S.core_four_sees sA sJ p Ij cx rx).1
      · exact (S.core_four_sees sA sJ p Ij cx rx).2
    exact miss w (sym _ _ (S.c.join ht px qe axe (S.c.new_succ ht (qW w)) pv' ex.symm ev))
  set lW := S.c.l (t + 1) (k, .hv (.wall A.w)) with hlW
  have cov := cover7 (newW A.w) six
  have allW : ∀ w, S.c.l (t + 1) (k, .hv (.wall w)) = lW := fun w =>
    (cov _).resolve_left (newW w)
  -- labels of present vertices of roles 1, 2, 3
  have inCore : ∀ z : V B A J, S.c.P (t + 1) z → z.1 < S.K → z.2.role ≠ .four →
      S.c.l (t + 1) z ∈ S.coreLabs t := by
    intro z pz zK rz
    refine (cov _).resolve_right fun eq => rz ?_
    exact S.same_role ht' pz (S.c.new_succ ht (qW A.w)) zK kK eq
  have mate : ∀ z : V B A J, S.c.P (t + 1) z → z.1 < S.K → z.2.role ≠ .four →
      ∃ x, S.Core x ∧ S.c.P t x ∧ S.c.l (t + 1) x = S.c.l (t + 1) z ∧ x.2.role = z.2.role := by
    intro z pz zK rz
    obtain ⟨x, cx, px, ex⟩ := S.mem_coreLabs_iff.mp (inCore z pz zK rz)
    rw [← S.c.kept ht qe px] at ex
    exact ⟨x, cx, px, ex, S.same_role ht' (S.c.old_succ ht px) pz (S.core_lt cx) zK ex⟩
  have hbase : S.base (t + 1) = S.base t := S.base_succ ht qe
  have mr : S.c.l (t + 1) (p.red j) ∈ S.coreLabs t :=
    inCore _ (S.c.new_succ ht qr) jK (by simp)
  have mb : S.c.l (t + 1) (p.blue j) ∈ S.coreLabs t :=
    inCore _ (S.c.new_succ ht qb) jK (by simp)
  have labs : ∀ c ∈ S.coreLabs t, c ∈ S.base t ∨ c = S.c.l (t + 1) (p.red j) ∨
      c = S.c.l (t + 1) (p.blue j) := by
    have sub : insert (S.c.l (t + 1) (p.red j)) (insert (S.c.l (t + 1) (p.blue j)) (S.base t))
        ⊆ S.coreLabs t := by
      intro c hc
      simp only [Finset.mem_insert] at hc
      rcases hc with rfl | rfl | hc
      · exact mr
      · exact mb
      · exact S.base_sub ht.le hc
    have c6 : (insert (S.c.l (t + 1) (p.red j)) (insert (S.c.l (t + 1) (p.blue j))
        (S.base t))).card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [dRB, nr]), Finset.card_insert_of_notMem nbl,
        S.base_card ht.le]
    have le6 : (S.coreLabs t).card ≤ 6 := by
      have := card_labels (insert lW (S.coreLabs t))
      rw [Finset.card_insert_of_notMem (newW A.w)] at this
      omega
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    intro c hc
    rw [← eq] at hc
    simp only [Finset.mem_insert] at hc
    tauto
  have lab1 : ∀ z : V B A J, S.c.P (t + 1) z → z.1 < S.K → z.2.role = .one →
      S.c.l (t + 1) z = S.c.l (t + 1) S.r1 ∨ S.c.l (t + 1) z = S.c.l (t + 1) (p.red j) := by
    intro z pz zK rz
    rcases labs _ (inCore z pz zK (by rw [rz]; decide)) with m | m | m
    · rw [← hbase] at m
      have := S.base_of_role ht' pz zK m
      rw [rz] at this
      exact .inl this
    · exact .inr m
    · exact absurd (S.same_role ht' pz (S.c.new_succ ht qb) zK jK m) (by rw [rz]; simp)
  have lab2 : ∀ z : V B A J, S.c.P (t + 1) z → z.1 < S.K → z.2.role = .two →
      S.c.l (t + 1) z = S.c.l (t + 1) S.r2 ∨ S.c.l (t + 1) z = S.c.l (t + 1) (p.blue j) := by
    intro z pz zK rz
    rcases labs _ (inCore z pz zK (by rw [rz]; decide)) with m | m | m
    · rw [← hbase] at m
      have := S.base_of_role ht' pz zK m
      rw [rz] at this
      exact .inl this
    · exact absurd (S.same_role ht' pz (S.c.new_succ ht qr) zK jK m) (by rw [rz]; simp)
    · exact .inr m
  have lab3 : ∀ z : V B A J, S.c.P (t + 1) z → z.1 < S.K → z.2.role = .three →
      S.c.l (t + 1) z = S.c.l (t + 1) S.r3 := by
    intro z pz zK rz
    rcases labs _ (inCore z pz zK (by rw [rz]; decide)) with m | m | m
    · rw [← hbase] at m
      have := S.base_of_role ht' pz zK m
      rw [rz] at this
      exact this
    · exact absurd (S.same_role ht' pz (S.c.new_succ ht qr) zK jK m) (by rw [rz]; simp)
    · exact absurd (S.same_role ht' pz (S.c.new_succ ht qb) zK jK m) (by rw [rz]; simp)
  -- arrivals spread along edges between plain vertices
  have spread : ∀ z y : V B A J, S.c.Q t z → z.2.plain → z.1 < S.K → y.2.plain →
      S.I < y.1 → adj z y → S.c.Q t y := by
    intro z y qz pz zK py Iy ezy
    obtain ⟨x, cx, px, ex, rx⟩ := mate z (S.c.new_succ ht qz) zK (plain_role pz)
    have rx4 : x.2.role ≠ .four := rx ▸ plain_role pz
    by_cases py' : S.c.P (t + 1) y
    · rcases S.c.arrive ht py' with oy | qy
      · exact absurd (S.c.join ht oy qz (sym _ _ ezy) py' (S.c.old_succ ht px) rfl ex)
          (S.core_plain cx rx4 py Iy).2
      · exact qy
    · exact absurd (S.c.persist (t + 1) ht' (S.c.new_succ ht qz) (S.c.old_succ ht px) ex.symm py'
        ezy) (S.core_plain cx rx4 py Iy).1
  -- body vertices of `k` with a proper clock row arrive
  have bplain : ∀ (i : Fin B) (b : A.B), ((i, .hv (.body b)) : V B A J).2.plain :=
    fun _ _ => ⟨_, rfl, rfl⟩
  have partQ : ∀ b, PartialN A.sees b → S.c.Q t (k, .hv (.body b)) := by
    rintro b ⟨⟨u, su⟩, ⟨u', nu'⟩⟩
    have a1 : adj ((k, .hv (.wall u)) : V B A J) (k, .hv (.body b)) := adj_same.mpr su
    have a2 : ¬ adj ((k, .hv (.wall u')) : V B A J) (k, .hv (.body b)) :=
      fun h => nu' (adj_same.mp h)
    have pu := S.c.new_succ ht (qW u)
    have pu' := S.c.new_succ ht (qW u')
    by_cases pz : S.c.P (t + 1) (k, .hv (.body b))
    · rcases S.c.arrive ht pz with oz | qz
      · exfalso
        obtain ⟨x, cx, px, ex, rx⟩ := mate _ pz kK (plain_role (bplain k b))
        rw [S.c.kept ht qe px, S.c.kept ht qe oz] at ex
        have rx4 : x.2.role ≠ .four := rx ▸ plain_role (bplain k b)
        have nu1 : ¬ S.c.P t ((k, .hv (.wall u)) : V B A J) := fun h => S.c.disj t ht _ h (qW u)
        have nu2 : ¬ S.c.P t ((k, .hv (.wall u')) : V B A J) := fun h => S.c.disj t ht _ h (qW u')
        have hp := S.c.persist t ht.le
        have xu : adj x (k, .hv (.wall u)) := hp oz px ex.symm nu1 (sym _ _ a1)
        have xu' := (S.core_uniform cx rx4 k u u').mp xu
        exact a2 (sym _ _ (hp px oz ex nu2 xu'))
      · exact qz
    · exfalso
      exact a2 (S.c.persist (t + 1) ht' pu pu' ((allW u).trans (allW u').symm) pz a1)
  -- the whole body of `k` arrives
  have bodyQ : ∀ b, S.c.Q t (k, .hv (.body b)) := by
    classical
    have inv : ∀ x y, A.edge x y →
        decide (S.c.Q t (k, .hv (.body x))) = decide (S.c.Q t (k, .hv (.body y))) := by
      intro x y exy
      have f : ∀ x y, A.edge x y → S.c.Q t (k, .hv (.body x)) → S.c.Q t (k, .hv (.body y)) :=
        fun x y exy q => spread _ _ q (bplain k x) kK (bplain k y) Ik (adj_same.mpr exy)
      exact decide_eq_decide.mpr ⟨f x y exy, f y x (sA x y exy)⟩
    intro b
    obtain ⟨y, sy, py⟩ := A.anchor _ inv b
    have := partQ y py
    simpa [this] using sy.symm
  -- the clock is the one of block `j`
  have kj : k = j := by
    obtain ⟨x0, hx0, ax0, -⟩ := A.solid false
    have out0 : (Vertex.body x0 : Vertex A J).output = 0 := by
      simp [output, ax0, hx0, paint]
    have qk := bodyQ x0
    have rk : ((k, .hv (.body x0)) : V B A J).2.role = .one := by
      show roleOf _ = _; rw [out0]; rfl
    have a4k : adj S.r4 ((k, .hv (.body x0)) : V B A J) := by
      change adj ((S.I, .u4) : V B A J) _
      rw [adj_earlier Ik rfl]; show readsOf _ _ = true; rw [out0]; rfl
    have lk : S.c.l (t + 1) (k, .hv (.body x0)) = S.c.l (t + 1) (p.red j) := by
      rcases lab1 _ (S.c.new_succ ht qk) kK rk with m | m
      · exfalso
        apply S.arr_extra ht qk a4k
        rw [m, S.c.kept ht qe (S.pr1 ht.le)]
        exact S.mem_base_rep (r := .one)
      · exact m
    -- a probe of the later block tells the two apart
    have dist : ∀ (m' : Fin B) (σ τ : V B A J), S.I < m' → m' < S.K → S.c.Q t σ → σ.2.plain →
        S.I < σ.1 → S.c.P (t + 1) τ → S.c.l (t + 1) σ = S.c.l (t + 1) τ →
        adj ((m', .probe 2) : V B A J) σ → ¬ adj ((m', .probe 2) : V B A J) τ → False := by
      intro m' σ τ Im mK qσ pσ Iσ pτ eστ a1 a2
      have pσ' := S.c.new_succ ht qσ
      by_cases pπ : S.c.P (t + 1) (m', .probe 2)
      · have lπ := lab3 _ pπ mK rfl
        rcases S.c.arrive ht pπ with oπ | qπ
        · rw [S.c.kept ht qe oπ, S.c.kept ht qe (S.pr3 ht.le)] at lπ
          have nσ : ¬ S.c.P t σ := fun h => S.c.disj t ht _ h qσ
          exact S.r3_misses Iσ (fun r h => plain_reads pσ h)
            (S.c.persist t ht.le oπ (S.pr3 ht.le) lπ nσ a1)
        · have := S.c.join ht (S.pr1 ht.le) qπ (S.r1_pp Im) (S.pr1 ht') (S.pr3 ht') rfl lπ.symm
          exact probe_isolated' this
      · exact a2 (sym _ _ (S.c.persist (t + 1) ht' pσ' pτ eστ pπ (sym _ _ a1)))
    by_contra nkj
    rcases lt_or_gt_of_ne nkj with c | c
    · refine dist j _ _ Ij jK qk (bplain k x0) Ik (S.c.new_succ ht qr) lk ?_ probe_isolated
      rw [adj_later c rfl]; exact (pp_reads _).mpr (.inl rk)
    · refine dist k _ _ Ik kK qr (p.red_plain j) Ij (S.c.new_succ ht qk) lk.symm ?_ probe_isolated
      change adj ((k, .probe 2) : V B A J) (j, .hv (.job p.r))
      rw [adj_later c rfl]; exact (pp_reads _).mpr (.inl ((p.red_role (A := A) j)))
  subst k
  -- the output labels
  refine ⟨qW, bodyQ, qr, fun u u' e' q => spread _ _ q ⟨_, rfl, rfl⟩ jK ⟨_, rfl, rfl⟩ Ij
    (adj_same.mpr e'), ?_⟩
  set l1 := S.c.l (t + 1) S.r1
  set l2 := S.c.l (t + 1) S.r2
  set l3 := S.c.l (t + 1) S.r3
  set l4 := S.c.l (t + 1) S.r4
  set lr := S.c.l (t + 1) (p.red j)
  set lb := S.c.l (t + 1) (p.blue j)
  have b1 : l1 ∈ S.base t := by rw [← hbase]; simp [base, l1]
  have b2 : l2 ∈ S.base t := by rw [← hbase]; simp [base, l2]
  have b3 : l3 ∈ S.base t := by rw [← hbase]; simp [base, l3]
  have b4 : l4 ∈ S.base t := by rw [← hbase]; simp [base, l4]
  have cW : ∀ c ∈ S.base t, c ≠ lW := fun c hc h => newW A.w (by rw [← hlW, ← h]; exact S.base_sub ht.le hc)
  have d12 : l1 ≠ l2 := S.roles ht' (S.pr1 ht') (S.pr2 ht') S.IK S.IK (by simp)
  have d13 : l1 ≠ l3 := S.roles ht' (S.pr1 ht') (S.pr3 ht') S.IK S.IK (by simp)
  have d23 : l2 ≠ l3 := S.roles ht' (S.pr2 ht') (S.pr3 ht') S.IK S.IK (by simp)
  have dr1 : lr ≠ l1 := fun h => nr (by rw [h]; exact b1)
  have dr2 : lr ≠ l2 := fun h => nr (by rw [h]; exact b2)
  have dr3 : lr ≠ l3 := fun h => nr (by rw [h]; exact b3)
  have db1 : lb ≠ l1 := fun h => nbl (by rw [h]; exact b1)
  have db2 : lb ≠ l2 := fun h => nbl (by rw [h]; exact b2)
  have db3 : lb ≠ l3 := fun h => nbl (by rw [h]; exact b3)
  have drW : lr ≠ lW := fun h => newW A.w (by rw [← hlW, ← h]; exact mr)
  have dbW : lb ≠ lW := fun h => newW A.w (by rw [← hlW, ← h]; exact mb)
  have d1W := cW _ b1
  have d2W := cW _ b2
  have d3W := cW _ b3
  refine ⟨pick lr lb l1 l2 lW l3, ?_, ?_⟩
  · intro c c' e'
    fin_cases c <;> fin_cases c' <;> simp only [pick] at e' <;>
      first | rfl | exact absurd e' (by assumption) | exact absurd e'.symm (by assumption)
  · intro x qx
    have px := S.c.new_succ ht qx
    -- plain arrivals
    have plainLab : ∀ y : Vertex A J, y.isWall = false → S.c.Q t (j, .hv y) →
        S.c.l (t + 1) (j, .hv y) = pick lr lb l1 l2 lW l3 y.output := by
      intro y hy qy
      have py := S.c.new_succ ht qy
      have role : ((j, .hv y) : V B A J).2.role = roleOf y.output := rfl
      have a4 : adj S.r4 ((j, .hv y) : V B A J) ↔ readsOf y.output .four = true := by
        change adj ((S.I, .u4) : V B A J) _ ↔ _
        rw [adj_earlier Ij rfl]; rfl
      have nyr : readsOf y.output .four = false →
          S.c.l (t + 1) (j, .hv y) ≠ lr := by
        intro hr eq
        have := S.c.join ht (S.pr4 ht.le) qr (S.r4_red p Ij) (S.pr4 ht') py rfl eq
        rw [a4, hr] at this; exact Bool.false_ne_true this
      have nyb : readsOf y.output .four = false →
          S.c.l (t + 1) (j, .hv y) ≠ lb := by
        intro hr eq
        have := S.c.join ht (S.pr4 ht.le) qb (S.r4_blue p Ij) (S.pr4 ht') py rfl eq
        rw [a4, hr] at this; exact Bool.false_ne_true this
      have extra : readsOf y.output .four = true → S.c.l (t + 1) (j, .hv y) ∉ S.base t :=
        fun hr => S.arr_extra ht qy (a4.mpr hr)
      have h4 := out_ne4 hy
      generalize hc : y.output = c at role a4 nyr nyb extra h4
      fin_cases c
      · rcases lab1 _ py jK role with m | m
        · exact absurd (m ▸ b1) (extra rfl)
        · exact m
      · rcases lab2 _ py jK role with m | m
        · exact absurd (m ▸ b2) (extra rfl)
        · exact m
      · rcases lab1 _ py jK role with m | m
        · exact m
        · exact absurd m (nyr rfl)
      · rcases lab2 _ py jK role with m | m
        · exact m
        · exact absurd m (nyb rfl)
      · exact absurd rfl h4
      · exact lab3 _ py jK role
    cases x with
    | wall w => exact allW w
    | body b => exact plainLab _ rfl qx
    | job u => exact plainLab _ rfl qx

end Setting

end Lax334601Proofs.CW7.Ordinary
