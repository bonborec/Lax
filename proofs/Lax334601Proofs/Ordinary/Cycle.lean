import Lax334601Proofs.Ordinary.Interval

/-!
Lemma cycle (obstruction to a merger): once a clock vertex of block `i` is present, the
front `f¹` of block `i - 1` shares the label of `r₁`, and the five-cycle of block `i` is
wholly outside, at most two cycle vertices can ever be present in the interval.
-/

namespace Lax334601Proofs.CW7.Ordinary

set_option autoImplicit false

open Vertex

/-! ## The finite case analysis -/

/-- The five-cycle `y, z¹, f¹, z², f²` in cyclic order. -/
def cadj (a b : Fin 5) : Bool := (a.val + 1) % 5 == b.val || (b.val + 1) % 5 == a.val
/-- Incidence to `r₄`. -/
def inc4 (a : Fin 5) : Bool := a.val != 0
/-- Incidence to the clock vertex. -/
def incw (a : Fin 5) : Bool := a.val % 2 == 0

def all5 (p : Fin 5 → Bool) : Bool := (List.finRange 5).all p

theorem all5_true {p : Fin 5 → Bool} : all5 p = true ↔ ∀ a, p a = true := by
  simp [all5, List.all_eq_true]

def cnt (p : Fin 5 → Bool) : ℕ := ((List.finRange 5).filter p).length

def cond3 (st : Fin 5 → Fin 3) (lb : Fin 5 → Bool) : Bool :=
  all5 (fun a => all5 fun b => all5 fun e =>
    !(st a == 1 && st b == 1 && lb a == lb b && st e != 1) || (cadj a e == cadj b e))

def cond4 (st : Fin 5 → Fin 3) (lb : Fin 5 → Bool) : Bool :=
  all5 (fun a => all5 fun b =>
    !(st a == 2 && st b == 2 && lb a == lb b) || (inc4 a == inc4 b && incw a == incw b))

def cond5 (st : Fin 5 → Fin 3) (lb : Fin 5 → Bool) : Bool :=
  all5 (fun a => all5 fun o =>
    !(st a == 2 && st o == 1 && lb a == lb o) ||
      (!cadj a o && (!inc4 a || inc4 o) && (!incw a || incw o)))

def cond6 (st : Fin 5 → Fin 3) (lb : Fin 5 → Bool) : Bool :=
  all5 (fun a => all5 fun b => all5 fun e =>
    !(st a != 0 && st b != 0 && lb a == lb b && st e == 0) || (cadj a e == cadj b e))

/-- States: 0 absent after the union, 1 old, 2 arriving. -/
def cycOK (st : Fin 5 → Fin 3) (lb : Fin 5 → Bool) : Bool :=
  decide (cnt (fun a => st a != 0) ≤ 2) || !decide (cnt (fun a => st a == 1) ≤ 2) ||
    !(cond6 st lb && cond3 st lb && cond4 st lb && cond5 st lb)

def vec5 {α : Type} (a0 a1 a2 a3 a4 : α) : Fin 5 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | _ => a4

theorem vec5_eta {α : Type} (f : Fin 5 → α) : vec5 (f 0) (f 1) (f 2) (f 3) (f 4) = f := by
  funext a
  match a with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl

theorem cycOK_all : ∀ s0 s1 s2 s3 s4 : Fin 3, ∀ b0 b1 b2 b3 b4 : Bool,
    cycOK (vec5 s0 s1 s2 s3 s4) (vec5 b0 b1 b2 b3 b4) = true := by
  decide +kernel

theorem bool_imp {X Y : Bool} (h : X = true → Y = true) : (!X || Y) = true := by
  cases X <;> cases Y <;> simp_all

theorem cyc_fin (st : Fin 5 → Fin 3) (lb : Fin 5 → Bool)
    (h0 : cnt (fun a => st a == 1) ≤ 2)
    (c3 : ∀ a b, st a = 1 → st b = 1 → lb a = lb b → ∀ e, st e ≠ 1 → cadj a e = cadj b e)
    (c4 : ∀ a b, st a = 2 → st b = 2 → lb a = lb b → inc4 a = inc4 b ∧ incw a = incw b)
    (c5 : ∀ a o, st a = 2 → st o = 1 → lb a = lb o →
      cadj a o = false ∧ (inc4 a = true → inc4 o = true) ∧ (incw a = true → incw o = true))
    (c6 : ∀ a b, st a ≠ 0 → st b ≠ 0 → lb a = lb b → ∀ e, st e = 0 → cadj a e = cadj b e) :
    cnt (fun a => st a != 0) ≤ 2 := by
  have key := cycOK_all (st 0) (st 1) (st 2) (st 3) (st 4) (lb 0) (lb 1) (lb 2) (lb 3) (lb 4)
  rw [vec5_eta, vec5_eta] at key
  have b3 : cond3 st lb = true := by
    simp only [cond3, all5_true]
    intro a b e
    apply bool_imp
    intro hX
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hX
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hX
    simp [c3 a b h1 h2 h3 e h4]
  have b4 : cond4 st lb = true := by
    simp only [cond4, all5_true]
    intro a b
    apply bool_imp
    intro hX
    simp only [Bool.and_eq_true, beq_iff_eq] at hX
    obtain ⟨⟨h1, h2⟩, h3⟩ := hX
    have := c4 a b h1 h2 h3
    simp [this.1, this.2]
  have b5 : cond5 st lb = true := by
    simp only [cond5, all5_true]
    intro a o
    apply bool_imp
    intro hX
    simp only [Bool.and_eq_true, beq_iff_eq] at hX
    obtain ⟨⟨h1, h2⟩, h3⟩ := hX
    obtain ⟨e1, e2, e3⟩ := c5 a o h1 h2 h3
    cases h4 : inc4 a <;> cases h5 : incw a <;> simp_all
  have b6 : cond6 st lb = true := by
    simp only [cond6, all5_true]
    intro a b e
    apply bool_imp
    intro hX
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hX
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hX
    simp [c6 a b h1 h2 h3 e h4]
  have b0 : decide (cnt (fun a => st a == 1) ≤ 2) = true := decide_eq_true h0
  simp only [cycOK, b0, b3, b4, b5, b6, Bool.and_self, Bool.not_true, Bool.or_false,
    decide_eq_true_eq] at key
  exact key

theorem cnt_eq (p : Fin 5 → Bool) : cnt p = (Finset.univ.filter (fun a => p a = true)).card := by
  rw [Fin.univ_def]
  simp [cnt, Finset.filter]

/-! ## The cycle vertices of a block -/

variable {B : ℕ} {A : Board} {J : Jobs}

def cv : Fin 5 → Loc A J
  | ⟨0, _⟩ => .y
  | ⟨1, _⟩ => .z1
  | ⟨2, _⟩ => .f1
  | ⟨3, _⟩ => .z2
  | _ => .f2

theorem cv_role (a : Fin 5) : (cv a : Loc A J).role = .one := by
  fin_cases a <;> rfl

theorem cv_reads (a : Fin 5) (r : Role) : (cv a : Loc A J).reads r = (r == .four && inc4 a) := by
  fin_cases a <;> cases r <;> rfl

theorem cv_inside (a b : Fin 5) : Loc.inside (cv a : Loc A J) (cv b) ↔ cadj a b = true := by
  fin_cases a <;> fin_cases b <;> exact Iff.rfl

theorem adj_cv {i : Fin B} (a b : Fin 5) :
    adj ((i, cv a) : V B A J) (i, cv b) ↔ cadj a b = true :=
  adj_same.trans (cv_inside a b)

theorem adj_early_cv {j i : Fin B} (h : j < i) {v : Loc A J} (hf : v.front = false) (a : Fin 5) :
    adj ((j, v) : V B A J) (i, cv a) ↔ v.role = .four ∧ inc4 a = true := by
  rw [adj_earlier h hf, cv_reads]
  simp

theorem adj_wall_cv {i : Fin B} (w : A.W) (a : Fin 5) :
    adj ((i, .hv (.wall w)) : V B A J) (i, cv a) ↔ incw a = true := by
  rw [adj_same]
  fin_cases a <;> exact Iff.rfl

theorem front_wall {f i : Fin B} (hf : f.val + 1 = i.val) (w : A.W) :
    ¬ adj ((f, .f1) : V B A J) (i, .hv (.wall w)) := by
  have h : f < i := by rw [Fin.lt_def]; omega
  rw [adj_lt h]
  simp [later, Loc.front, Loc.clock, hf]

theorem u4_u1 {i : Fin B} : ¬ adj ((i, .u4) : V B A J) (i, .u1) := by
  rw [adj_same]; simp [Loc.inside, Loc.cyc]

theorem cadj_comm (a b : Fin 5) : cadj a b = cadj b a := by revert a b; decide

/-- Two cycle neighbors of every cycle vertex. -/
theorem cyc_nbrs (a : Fin 5) : ∃ b c, b ≠ c ∧ b ≠ a ∧ c ≠ a ∧ cadj a b = true ∧ cadj a c = true := by
  revert a; decide

namespace Setting

variable (S : Setting B A J)

open Classical in
/-- The cycle vertices of block `i` present at point `t`. -/
noncomputable def cyc (i : Fin B) (t : ℕ) : Finset (Fin 5) :=
  Finset.univ.filter (fun a => S.c.P t (i, cv a))

theorem mem_cyc {i : Fin B} {t : ℕ} {a : Fin 5} : a ∈ S.cyc i t ↔ S.c.P t (i, cv a) := by
  simp [cyc]

theorem three_le {s : Finset (Fin 5)} {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) : 3 ≤ s.card := by
  have : ({a, b, c} : Finset (Fin 5)) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have e : ({a, b, c} : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  exact e ▸ Finset.card_le_card this

/-- One step of Lemma cycle. -/
theorem cycle_step (sA : A.Symm) (sJ : J.Symm) {i f : Fin B} (hIi : S.I < i) (hiK : i < S.K)
    (hf : f.val + 1 = i.val) {w : A.W} {t : ℕ} (ht : t < S.c.m)
    (hw : S.c.P t (i, .hv (.wall w))) (hff : S.c.P t (f, .f1))
    (hfl : S.c.l t (f, .f1) = S.c.l t S.r1) (hc : (S.cyc i t).card ≤ 2) :
    (S.cyc i (t + 1)).card ≤ 2 := by
  have sym := fun x y (e : adj x y) => adj_symm (B := B) sA sJ e
  have ht' : t + 1 ≤ S.c.m := ht
  by_cases hq : ∃ q, S.c.Q t q
  swap
  · push Not at hq
    have : S.cyc i (t + 1) = S.cyc i t := by
      ext a
      rw [mem_cyc, mem_cyc]
      constructor
      · intro h
        rcases S.c.arrive ht h with h | h
        · exact h
        · exact (hq _ h).elim
      · exact S.c.old_succ ht
    rw [this]; exact hc
  obtain ⟨q, hq⟩ := hq
  have fi : f < i := by rw [Fin.lt_def]; omega
  have fK : f < S.K := fi.trans hiK
  have pI := S.present_I (Nat.le_of_lt ht)
  have pI' := S.present_I ht'
  -- the clock vertex differs from `r₄`
  have absent3 : ¬ S.c.P t (i, .y) ∨ ¬ S.c.P t (i, .z1) ∨ ¬ S.c.P t (i, .z2) := by
    by_contra n
    push Not at n
    have := three_le (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
      (S.mem_cyc.mpr n.1) (S.mem_cyc.mpr n.2.1) (S.mem_cyc.mpr n.2.2)
    omega
  have wr4 : S.c.l t (i, .hv (.wall w)) ≠ S.c.l t S.r4 := by
    rcases absent3 with h | h | h
    · refine S.sep' (Nat.le_of_lt ht) hw (pI _) h ?_
      have e1 : adj ((i, .hv (.wall w)) : V B A J) (i, .y) := (adj_wall_cv w 0).mpr rfl
      have e2 : ¬ adj (S.r4 : V B A J) (i, .y) := fun e => by
        have := (adj_early_cv hIi (v := .u4) rfl 0).mp e; exact absurd this.2 (by decide)
      exact fun iff => e2 (iff.mp e1)
    · refine S.sep' (Nat.le_of_lt ht) hw (pI _) h ?_
      have e1 : ¬ adj ((i, .hv (.wall w)) : V B A J) (i, .z1) := fun e => by
        have := (adj_wall_cv w 1).mp e; exact absurd this (by decide)
      have e2 : adj (S.r4 : V B A J) (i, .z1) := (adj_early_cv hIi (v := .u4) rfl 1).mpr ⟨rfl, rfl⟩
      exact fun iff => e1 (iff.mpr e2)
    · refine S.sep' (Nat.le_of_lt ht) hw (pI _) h ?_
      have e1 : ¬ adj ((i, .hv (.wall w)) : V B A J) (i, .z2) := fun e => by
        have := (adj_wall_cv w 3).mp e; exact absurd this (by decide)
      have e2 : adj (S.r4 : V B A J) (i, .z2) := (adj_early_cv hIi (v := .u4) rfl 3).mpr ⟨rfl, rfl⟩
      exact fun iff => e1 (iff.mpr e2)
  have hw' : S.c.P (t + 1) (i, .hv (.wall w)) := S.c.old_succ ht hw
  have wr4' : (S.c.l (t + 1)) (i, .hv (.wall w)) ≠ (S.c.l (t + 1)) S.r4 := by
    rw [S.c.kept ht hq hw, S.c.kept ht hq (S.pr4 (Nat.le_of_lt ht))]; exact wr4
  have IK := S.IK
  -- the labels of present cycle vertices avoid the five labels
  have avoid : ∀ a, S.c.P (t + 1) (i, cv a) →
      (S.c.l (t + 1)) (i, cv a) ∉ ({(S.c.l (t + 1)) S.r1, (S.c.l (t + 1)) S.r2, (S.c.l (t + 1)) S.r3, (S.c.l (t + 1)) S.r4, (S.c.l (t + 1)) (i, .hv (.wall w))} : Finset Label) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, S.roles ht' ha (S.pr2 ht') hiK IK (by rw [cv_role, S.r2_role]; decide),
      S.roles ht' ha (S.pr3 ht') hiK IK (by rw [cv_role, S.r3_role]; decide),
      S.roles ht' ha (S.pr4 ht') hiK IK (by rw [cv_role, S.r4_role]; decide),
      S.roles ht' ha hw' hiK hiK (by rw [cv_role]; exact (by decide : Role.one ≠ Role.four))⟩
    intro e1
    by_cases old : S.c.P t (i, cv a)
    · -- an old cycle vertex has an absent cycle neighbor
      obtain ⟨b, b', hbb, hba, hba', eb, eb'⟩ := cyc_nbrs a
      have nb : ¬ S.c.P t (i, cv b) ∨ ¬ S.c.P t (i, cv b') := by
        by_contra n
        push Not at n
        have := three_le hba.symm hba'.symm hbb (S.mem_cyc.mpr old) (S.mem_cyc.mpr n.1)
          (S.mem_cyc.mpr n.2)
        omega
      have k : ∀ c, cadj a c = true → ¬ S.c.P t (i, cv c) →
          S.c.l t (i, cv a) ≠ S.c.l t S.r1 := by
        intro c hc nc
        refine S.sep' (Nat.le_of_lt ht) old (pI _) nc fun iff => ?_
        have := (adj_early_cv hIi (v := .u1) rfl c).mp (iff.mp ((adj_cv a c).mpr hc))
        exact absurd this.1 (by simp [Loc.role])
      have e2 : S.c.l t (i, cv a) = S.c.l t S.r1 := by
        rw [← S.c.kept ht hq old, ← S.c.kept ht hq (S.pr1 (Nat.le_of_lt ht))]; exact e1
      rcases nb with nb | nb
      · exact k b eb nb e2
      · exact k b' eb' nb e2
    · have arr : S.c.Q t (i, cv a) := (S.c.arrive ht ha).resolve_left old
      by_cases h4 : inc4 a = true
      · have e : adj (S.r4 : V B A J) (i, cv a) := (adj_early_cv hIi (v := .u4) rfl a).mpr ⟨rfl, h4⟩
        exact u4_u1 (S.c.join ht (S.pr4 (Nat.le_of_lt ht)) arr e (S.pr4 ht') (S.pr1 ht') rfl
          e1.symm)
      · have a0 : a = 0 := by revert h4; fin_cases a <;> decide
        subst a0
        have e : adj ((i, .hv (.wall w)) : V B A J) (i, cv 0) := (adj_wall_cv w 0).mpr rfl
        have ef : (S.c.l (t + 1)) (f, .f1) = (S.c.l (t + 1)) S.r1 :=
          S.c.refine (Nat.le_succ t) ht' hff (S.pr1 (Nat.le_of_lt ht)) hfl
        have := S.c.join ht hw arr e hw' (S.c.old_succ ht hff) rfl (ef.trans e1.symm)
        exact front_wall hf w (sym _ _ this)
  -- the two labels left for the present cycle vertices
  have d12 := S.roles ht' (S.pr1 ht') (S.pr2 ht') IK IK (by simp)
  have d13 := S.roles ht' (S.pr1 ht') (S.pr3 ht') IK IK (by simp)
  have d14 := S.roles ht' (S.pr1 ht') (S.pr4 ht') IK IK (by simp)
  have d23 := S.roles ht' (S.pr2 ht') (S.pr3 ht') IK IK (by simp)
  have d24 := S.roles ht' (S.pr2 ht') (S.pr4 ht') IK IK (by simp)
  have d34 := S.roles ht' (S.pr3 ht') (S.pr4 ht') IK IK (by simp)
  have dw1 := S.roles ht' hw' (S.pr1 ht') hiK IK (by exact (by decide : Role.four ≠ Role.one))
  have dw2 := S.roles ht' hw' (S.pr2 ht') hiK IK (by exact (by decide : Role.four ≠ Role.two))
  have dw3 := S.roles ht' hw' (S.pr3 ht') hiK IK (by exact (by decide : Role.four ≠ Role.three))
  have hF : ({(S.c.l (t + 1)) S.r1, (S.c.l (t + 1)) S.r2, (S.c.l (t + 1)) S.r3, (S.c.l (t + 1)) S.r4, (S.c.l (t + 1)) (i, .hv (.wall w))} : Finset Label).card
      = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [d12, d13, d14, Ne.symm dw1]),
      Finset.card_insert_of_notMem (by simp [d23, d24, Ne.symm dw2]),
      Finset.card_insert_of_notMem (by simp [d34, Ne.symm dw3]),
      Finset.card_pair (Ne.symm wr4')]
  have hT := Finset.card_univ_sdiff
    ({(S.c.l (t + 1)) S.r1, (S.c.l (t + 1)) S.r2, (S.c.l (t + 1)) S.r3, (S.c.l (t + 1)) S.r4, (S.c.l (t + 1)) (i, .hv (.wall w))} : Finset Label)
  rw [hF] at hT
  obtain ⟨α, β, hαβ, hT'⟩ := Finset.card_eq_two.mp (by rw [hT]; rfl)
  have two : ∀ a, S.c.P (t + 1) (i, cv a) → (S.c.l (t + 1)) (i, cv a) = α ∨ (S.c.l (t + 1)) (i, cv a) = β := by
    intro a ha
    have : (S.c.l (t + 1)) (i, cv a) ∈ Finset.univ \
        ({(S.c.l (t + 1)) S.r1, (S.c.l (t + 1)) S.r2, (S.c.l (t + 1)) S.r3, (S.c.l (t + 1)) S.r4, (S.c.l (t + 1)) (i, .hv (.wall w))} : Finset Label) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, avoid a ha⟩
    rw [hT'] at this
    simpa using this
  classical
  let st : Fin 5 → Fin 3 := fun a =>
    if S.c.P t (i, cv a) then 1 else if S.c.P (t + 1) (i, cv a) then 2 else 0
  let lb : Fin 5 → Bool := fun a => decide ((S.c.l (t + 1)) (i, cv a) = α)
  have st1 : ∀ a, st a = 1 ↔ S.c.P t (i, cv a) := by
    intro a; simp only [st]; split_ifs <;> simp_all
  have st2 : ∀ a, st a = 2 ↔ ¬ S.c.P t (i, cv a) ∧ S.c.P (t + 1) (i, cv a) := by
    intro a; simp only [st]; split_ifs <;> simp_all
  have st0 : ∀ a, st a ≠ 0 ↔ S.c.P (t + 1) (i, cv a) := by
    intro a; simp only [st]
    split_ifs with h1 h2
    · simp [S.c.old_succ ht h1]
    · simp [h2]
    · simp [h2]
  have arr : ∀ a, st a = 2 → S.c.Q t (i, cv a) := fun a h =>
    (S.c.arrive ht ((st2 a).mp h).2).resolve_left ((st2 a).mp h).1
  have pres : ∀ a, st a = 1 ∨ st a = 2 → S.c.P (t + 1) (i, cv a) := by
    rintro a (h | h)
    · exact S.c.old_succ ht ((st1 a).mp h)
    · exact ((st2 a).mp h).2
  have lab : ∀ a b, S.c.P (t + 1) (i, cv a) → S.c.P (t + 1) (i, cv b) →
      (lb a = lb b ↔ (S.c.l (t + 1)) (i, cv a) = (S.c.l (t + 1)) (i, cv b)) := by
    intro a b ha hb
    rcases two a ha with e1 | e1 <;> rcases two b hb with e2 | e2 <;>
      simp [lb, e1, e2, hαβ, Ne.symm hαβ]
  have p4 := S.pr4 (Nat.le_of_lt ht)
  have inc4_iff : ∀ a, adj (S.r4 : V B A J) (i, cv a) ↔ inc4 a = true := fun a => by
    change adj ((S.I, .u4) : V B A J) (i, cv a) ↔ _
    rw [adj_early_cv hIi (v := .u4) rfl a]; simp [Loc.role]
  have incw_iff : ∀ a, adj ((i, .hv (.wall w)) : V B A J) (i, cv a) ↔ incw a = true :=
    fun a => adj_wall_cv w a
  have hp := S.c.persist t (Nat.le_of_lt ht)
  have hp' := S.c.persist (t + 1) ht'
  have key := cyc_fin st lb ?_ ?_ ?_ ?_ ?_
  · rw [cnt_eq] at key
    have : Finset.univ.filter (fun a => (st a != 0) = true) = S.cyc i (t + 1) := by
      ext a
      rw [Finset.mem_filter, mem_cyc, ← st0 a]
      simp
    rw [this] at key
    exact key
  · rw [cnt_eq]
    have : Finset.univ.filter (fun a => (st a == 1) = true) = S.cyc i t := by
      ext a
      rw [Finset.mem_filter, mem_cyc, ← st1 a]
      simp
    rw [this]; exact hc
  · intro a b ha hb hab e he
    have oa := (st1 a).mp ha
    have ob := (st1 b).mp hb
    have le := (lab a b (S.c.old_succ ht oa) (S.c.old_succ ht ob)).mp hab
    rw [S.c.kept ht hq oa, S.c.kept ht hq ob] at le
    have ne : ¬ S.c.P t (i, cv e) := fun h => he ((st1 e).mpr h)
    rw [Bool.eq_iff_iff, ← adj_cv (i := i) (A := A) (J := J), ← adj_cv (i := i) (A := A) (J := J)]
    exact ⟨fun x => hp oa ob le ne x, fun x => hp ob oa le.symm ne x⟩
  · intro a b ha hb hab
    have le := (lab a b (pres a (.inr ha)) (pres b (.inr hb))).mp hab
    refine ⟨?_, ?_⟩
    · rw [Bool.eq_iff_iff, ← inc4_iff, ← inc4_iff]
      exact ⟨fun x => S.c.join ht p4 (arr a ha) x (S.pr4 ht') (pres b (.inr hb)) rfl le.symm,
        fun x => S.c.join ht p4 (arr b hb) x (S.pr4 ht') (pres a (.inr ha)) rfl le⟩
    · rw [Bool.eq_iff_iff, ← incw_iff, ← incw_iff]
      exact ⟨fun x => S.c.join ht hw (arr a ha) x hw' (pres b (.inr hb)) rfl le.symm,
        fun x => S.c.join ht hw (arr b hb) x hw' (pres a (.inr ha)) rfl le⟩
  · intro a o ha ho hab
    have le := (lab a o (pres a (.inr ha)) (pres o (.inl ho))).mp hab
    have oo := (st1 o).mp ho
    refine ⟨?_, ?_, ?_⟩
    · cases hc' : cadj a o
      · rfl
      · have e : adj ((i, cv o) : V B A J) (i, cv a) := by
          rw [adj_cv, cadj_comm]; exact hc'
        exact absurd le.symm (S.c.cross_ne ht oo (arr a ha) e)
    · intro h4
      exact (inc4_iff o).mp
        (S.c.join ht p4 (arr a ha) ((inc4_iff a).mpr h4) (S.pr4 ht') (pres o (.inl ho)) rfl le.symm)
    · intro hw4
      exact (incw_iff o).mp
        (S.c.join ht hw (arr a ha) ((incw_iff a).mpr hw4) hw' (pres o (.inl ho)) rfl le.symm)
  · intro a b ha hb hab e he
    have pa := (st0 a).mp ha
    have pb := (st0 b).mp hb
    have le := (lab a b pa pb).mp hab
    have ne : ¬ S.c.P (t + 1) (i, cv e) := fun h => (st0 e).mpr h he
    rw [Bool.eq_iff_iff, ← adj_cv (i := i) (A := A) (J := J), ← adj_cv (i := i) (A := A) (J := J)]
    exact ⟨fun x => hp' pa pb le ne x, fun x => hp' pb pa le.symm ne x⟩

/-- **Lemma cycle.** -/
theorem cycle (sA : A.Symm) (sJ : J.Symm) {i f : Fin B} (hIi : S.I < i) (hiK : i < S.K)
    (hf : f.val + 1 = i.val) {w : A.W} {t0 : ℕ} (ht0 : t0 ≤ S.c.m)
    (hw : S.c.P t0 (i, .hv (.wall w))) (hff : S.c.P t0 (f, .f1))
    (hfl : S.c.l t0 (f, .f1) = S.c.l t0 S.r1) (hc : ∀ a, ¬ S.c.P t0 (i, cv a)) :
    ∀ t, t0 ≤ t → t ≤ S.c.m → (S.cyc i t).card ≤ 2 := by
  intro t h0
  induction t, h0 using Nat.le_induction with
  | base =>
    intro _
    have : S.cyc i t0 = ∅ := by
      ext a; simp [mem_cyc, hc a]
    rw [this]; simp
  | succ t h0 ih =>
    intro ht
    have hfi : f < i := by rw [Fin.lt_def]; omega
    exact S.cycle_step sA sJ hIi hiK hf ht (S.c.mono h0 (by omega) hw) (S.c.mono h0 (by omega) hff)
      (S.c.refine h0 (by omega) hff (S.pr1 ht0) hfl) (ih (by omega))

end Setting

end Lax334601Proofs.CW7.Ordinary
