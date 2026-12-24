import Lax334601Proofs.CW7.Combine

/-! Feasibility of items at a tree is equivalent to a packing into disjoint
rooted subtrees. The leaf admits the empty collection and a single unit; the
units of a collection can be distributed one per leaf; the extra red vertex of
an item can be added last on the seventh label. -/

namespace Lax334601Proofs.CW7
set_option autoImplicit false
open Vertex

variable {I : Type}

theorem units_symm : (units I).J.Symm := by
  rintro ⟨i, c⟩ ⟨j, d⟩ ⟨e, t⟩
  refine ⟨e.symm, ?_⟩
  cases c <;> cases d <;> simp_all [Shade.touch]

/-! ## The leaf -/

namespace Leaf

/-- Labels on the background of a leaf, with the second wall on the label
freed by merging the red poles. -/
def labA {J : Jobs} : Vertex board J → Label
  | .body (.pole false _) => 0
  | .body (.pole true false) => 2
  | .body (.pole true true) => 3
  | .body (.peg false) => 4
  | .body (.peg true) => 5
  | .wall false => 6
  | .wall true => 1
  | .job _ => 0

def injA {J : Jobs} : Vertex board J → Label
  | .body (.pole false false) => 0
  | .body (.pole false true) => 1
  | .body (.pole true false) => 2
  | .body (.pole true true) => 3
  | .body (.peg false) => 4
  | .body (.peg true) => 5
  | _ => 6

def bg {J : Jobs} : Vertex board J → Prop
  | .job _ => False
  | _ => True

def outA : Label → Color
  | 0 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 3 | _ => 4

theorem out_bg {J : Jobs} (u : Vertex board J) (h : bg u) : output u = outA (labA u) := by
  rcases u with (⟨b, t⟩ | t) | (_ | _) | _
  · cases b <;> cases t <;> rfl
  · cases t <;> rfl
  · rfl
  · rfl
  · exact h.elim

theorem tree_bg {J : Jobs} (sJ : J.Symm) : Tree (Vertex.adj (A := board) (J := J)) bg labA := by
  have sym := Vertex.adj_symm Leaf.board_symm sJ
  let P1 : Vertex board J → Prop := fun u => bg u ∧ u ≠ .wall true
  have t1 : Tree (Vertex.adj (A := board) (J := J)) P1 labA := by
    refine Tree.small (f := injA) ?_ _
    have key (x : Vertex board J) (hx : P1 x) :
        ∃ k : Fin 7, injA x = k ∧ ∀ y : Vertex board J, P1 y → injA y = k → y = x := by
      rcases x with (⟨b, t⟩ | t) | (_ | _) | _
      · refine ⟨_, rfl, fun y hy e => ?_⟩
        rcases y with (⟨b', t'⟩ | t') | (_ | _) | _
        · cases b <;> cases t <;> cases b' <;> cases t' <;> first | rfl | simp [injA] at e
        · cases b <;> cases t <;> cases t' <;> simp [injA] at e
        · cases b <;> cases t <;> simp [injA] at e
        · exact absurd rfl hy.2
        · exact hy.1.elim
      · refine ⟨_, rfl, fun y hy e => ?_⟩
        rcases y with (⟨b', t'⟩ | t') | (_ | _) | _
        · cases t <;> cases b' <;> cases t' <;> simp [injA] at e
        · cases t <;> cases t' <;> first | rfl | simp [injA] at e
        · cases t <;> simp [injA] at e
        · exact absurd rfl hy.2
        · exact hy.1.elim
      · refine ⟨_, rfl, fun y hy e => ?_⟩
        rcases y with (⟨b', t'⟩ | t') | (_ | _) | _
        · cases b' <;> cases t' <;> simp [injA] at e
        · cases t' <;> simp [injA] at e
        · rfl
        · exact absurd rfl hy.2
        · exact hy.1.elim
      · exact absurd rfl hx.2
      · exact hx.1.elim
    intro x y hx hy e
    obtain ⟨k, hk, u⟩ := key x hx
    exact (u y hy (e.symm.trans hk)).symm
  have lab1 (x : Vertex board J) (hx : P1 x) : labA x ≠ labA (.wall true : Vertex board J) := by
    rcases x with (⟨b, t⟩ | t) | (_ | _) | _
    · cases b <;> cases t <;> simp [labA]
    · cases t <;> simp [labA]
    · simp [labA]
    · exact absurd rfl hx.2
    · exact hx.1.elim
  have t2 := Tree.add sym t1 (.wall true) (fun h => h.2 rfl) lab1 (by
    intro x hx _ u hu _
    rcases u with (⟨_, _⟩ | _) | (_ | _) | _
    · exact .inr rfl
    · trivial
    · exact Bool.false_ne_true
    · exact absurd rfl hu.2
    · exact hu.1.elim)
  refine t2.congr (fun u => ?_) (fun _ _ => rfl)
  rcases u with _ | (_ | _) | _
  · simp [P1, bg]
  · exact iff_of_true trivial (.inl ⟨trivial, fun h => by cases h⟩)
  · exact iff_of_true trivial (.inr rfl)
  · simp [P1, bg]

/-- The empty collection is feasible at a leaf. -/
theorem empty {J : Jobs} (sJ : J.Symm) {S : J.V → Prop} (h : ∀ v, ¬ S v) :
    Feasible board J S := by
  have hk (u : Vertex board J) : keep S u ↔ bg u := by
    rcases u with _ | _ | v
    · simp [keep, bg]
    · simp [keep, bg]
    · simp [keep, bg, h v]
  refine ⟨labA, (tree_bg sJ).congr hk (fun _ _ => rfl), fun x y hx hy e => ?_⟩
  rw [out_bg x ((hk x).mp hx), out_bg y ((hk y).mp hy), e]

/-- Labels for adding one unit, by stage. -/
def labU (stage : ℕ) : Vertex board (units I).J → Label
  | .body (.pole false _) => 0
  | .body (.pole true _) => 2
  | .body (.peg false) => 4
  | .body (.peg true) => 5
  | .wall _ => 6
  | .job (_, .red) => if stage = 0 then 1 else 0
  | .job (_, .blue) => if stage ≤ 1 then 3 else 2
  | .job (_, .center) => 1

def outU : Label → Color
  | 0 => 0 | 2 => 1 | 4 => 2 | 5 => 3 | 6 => 4 | _ => 5

theorem out_unit (u : Vertex board (units I).J) : output u = outU (labU 2 u) := by
  rcases u with (⟨b, t⟩ | t) | _ | ⟨_, c⟩
  · cases b <;> cases t <;> rfl
  · cases t <;> rfl
  · rfl
  · cases c <;> rfl

theorem six {s : ℕ} {u : Vertex board (units I).J} (h : labU s u = 6) : ∃ w, u = .wall w := by
  rcases u with (⟨b, t⟩ | t) | w | ⟨_, c⟩
  · cases b <;> simp [labU] at h
  · cases t <;> simp [labU] at h
  · exact ⟨w, rfl⟩
  · cases c <;> simp [labU] at h <;> split_ifs at h <;> simp at h

theorem bg_lab {s : ℕ} {u : Vertex board (units I).J} (h : bg u) :
    labU s u ≠ 1 ∧ labU s u ≠ 3 := by
  rcases u with (⟨b, t⟩ | t) | w | ⟨_, c⟩
  · cases b <;> simp [labU]
  · cases t <;> simp [labU]
  · simp [labU]
  · exact h.elim

theorem bg_job {i : I} {c : Shade} {x : Vertex board (units I).J} (hx : bg x)
    (e : Vertex.adj x (.job (i, c))) : ∃ w, x = .wall w := by
  rcases x with _ | w | _
  · exact e.elim
  · exact ⟨w, rfl⟩
  · exact hx.elim

theorem wall_job {i : I} {c : Shade} (w : Bool) (hc : c ≠ .center) :
    Vertex.adj (A := board) (J := (units I).J) (.wall w) (.job (i, c)) := by
  change c.col ≠ none
  cases c <;> simp_all [Shade.col]

theorem job_ne {i : I} {c d : Shade} (h : c ≠ d) :
    (Vertex.job (i, c) : Vertex board (units I).J) ≠ .job (i, d) :=
  fun e => h (congrArg (fun v : I × Shade => v.2) (Vertex.job.inj e))

def hA (c : Label) : Label := if c = 3 then 2 else if c = 1 then 6 else c

theorem labA_U (u : Vertex board (units I).J) (h : bg u) : labU 0 u = hA (labA u) := by
  rcases u with (⟨b, t⟩ | t) | (_ | _) | _
  · cases b <;> cases t <;> rfl
  · cases t <;> rfl
  · rfl
  · rfl
  · exact h.elim

/-- One unit is feasible at a leaf. -/
theorem unit (i : I) : (units I).feasible .leaf {i} := by
  have sym := Vertex.adj_symm Leaf.board_symm (units_symm (I := I))
  let E := Vertex.adj (A := board) (J := (units I).J)
  let red : Vertex board (units I).J := .job (i, .red)
  let blue : Vertex board (units I).J := .job (i, .blue)
  let center : Vertex board (units I).J := .job (i, .center)
  have walls (s : ℕ) (c : Shade) (hc : c ≠ .center) (P : Vertex board (units I).J → Prop)
      (u : Vertex board (units I).J) (eu : labU s u = 6) : E u (.job (i, c)) := by
    obtain ⟨w, rfl⟩ := six eu
    exact wall_job w hc
  have t0 : Tree E bg (labU 0) := (tree_bg units_symm).map _ fun x y hx hy e => by
    rw [labA_U x hx, labA_U y hy, e]
  have t1 : Tree E (fun u => bg u ∨ u = red) (labU 0) := by
    refine Tree.add sym t0 red id (fun x hx => (bg_lab hx).1) ?_
    intro x hx e u _ eu
    obtain ⟨w, rfl⟩ := bg_job hx e
    exact walls 0 .red (by decide) bg u eu
  have t2 : Tree E (fun u => (bg u ∨ u = red) ∨ u = blue) (labU 0) := by
    refine Tree.add sym t1 blue (by rintro (h | h); exact h; exact job_ne (by decide) h) ?_ ?_
    · rintro x (hx | rfl)
      · exact (bg_lab hx).2
      · simp [labU, red, blue]
    · rintro x (hx | rfl) e u hu eu
      · obtain ⟨w, rfl⟩ := bg_job hx e
        exact walls 0 .blue (by decide) bg u eu
      · rcases hu with hu | rfl
        · exact absurd eu (bg_lab hu).1
        · exact ⟨rfl, trivial⟩
  have t3 : Tree E (fun u => (bg u ∨ u = red) ∨ u = blue) (labU 1) := t2.map _ (by
    have k (u : Vertex board (units I).J) (hu : (bg u ∨ u = red) ∨ u = blue) :
        labU 1 u = if labU 0 u = 1 then 0 else labU 0 u := by
      rcases hu with (hu | rfl) | rfl
      · rcases u with (⟨b, t⟩ | t) | w | _
        · cases b <;> rfl
        · cases t <;> rfl
        · rfl
        · exact hu.elim
      · rfl
      · rfl
    intro x y hx hy e
    rw [k x hx, k y hy, e])
  have t4 : Tree E (fun u => ((bg u ∨ u = red) ∨ u = blue) ∨ u = center) (labU 1) := by
    refine Tree.add sym t3 center (by rintro ((h | h) | h) <;> first | exact h | exact job_ne (by decide) h) ?_ ?_
    · rintro x ((hx | rfl) | rfl)
      · exact (bg_lab hx).1
      · simp [labU, red, center]
      · simp [labU, blue, center]
    · rintro x ((hx | rfl) | rfl) e u hu eu
      · obtain ⟨w, rfl⟩ := bg_job hx e
        exact (e rfl).elim
      · exact absurd e.2 (by simp [Shade.touch])
      · rcases hu with (hu | rfl) | rfl
        · exact absurd eu (bg_lab hu).2
        · exact absurd eu (by simp [labU, red, blue])
        · exact ⟨rfl, trivial⟩
  have t5 : Tree E (fun u => ((bg u ∨ u = red) ∨ u = blue) ∨ u = center) (labU 2) := t4.map _ (by
    have k (u : Vertex board (units I).J) (hu : ((bg u ∨ u = red) ∨ u = blue) ∨ u = center) :
        labU 2 u = if labU 1 u = 3 then 2 else labU 1 u := by
      rcases hu with ((hu | rfl) | rfl) | rfl
      · rcases u with (⟨b, t⟩ | t) | w | _
        · cases b <;> rfl
        · cases t <;> rfl
        · rfl
        · exact hu.elim
      · rfl
      · rfl
      · rfl
    intro x y hx hy e
    rw [k x hx, k y hy, e])
  refine ⟨labU 2, t5.congr (fun u => ?_) (fun _ _ => rfl), fun x y _ _ e => ?_⟩
  · rcases u with _ | _ | ⟨j, c⟩
    · simp [keep, bg]
    · simp [keep, bg]
    · change j ∈ ({i} : Finset I) ↔ _
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl
        cases c
        · exact .inl (.inl (.inr rfl))
        · exact .inl (.inr rfl)
        · exact .inr rfl
      · rintro (((h | h) | h) | h)
        · exact h.elim
        all_goals exact congrArg (fun v : I × Shade => v.1) (Vertex.job.inj h)
  · exact (out_unit x).trans ((congrArg outU e).trans (out_unit y).symm)

end Leaf

/-! ## Combining toward the root -/

theorem Feasible.congr {A : Board} {J : Jobs} {S S' : J.V → Prop} (h : ∀ v, S v ↔ S' v)
    (f : Feasible A J S) : Feasible A J S' := by
  have : S = S' := funext fun v => propext (h v)
  subst this
  exact f

theorem pair_symm (l r : Shape) : ∀ i, (Shape.pair l.board r.board i).Symm
  | false => Shape.board_symm l
  | true => Shape.board_symm r

/-- The background with no jobs is feasible at every tree. -/
theorem Shape.empty {J : Jobs} (sJ : J.Symm) {S : J.V → Prop} (h : ∀ v, ¬ S v) :
    ∀ t : Shape, Feasible t.board J S
  | .leaf => Leaf.empty sJ h
  | .fork l r =>
    (Branch.combine (a := Shape.pair l.board r.board) (S0 := S) (S1 := S)
      (fun v h0 _ => h v h0) (pair_symm l r) sJ (fun v _ h0 _ => (h v h0).elim)
      (Shape.empty sJ h l) (Shape.empty sJ h r)).congr (fun _ => or_self_iff)

namespace Tasks
variable (F : Tasks I) [DecidableEq I]

/-- Disjoint collections at the two children combine. -/
theorem join (sJ : F.J.Symm) {l r : Shape} {A B : Finset I} (d : Disjoint A B)
    (hl : F.feasible l A) (hr : F.feasible r B) : F.feasible (.fork l r) (A ∪ B) := by
  refine (Branch.combine (a := Shape.pair l.board r.board) (S0 := F.active A) (S1 := F.active B)
    (fun _ h0 h1 => Finset.disjoint_left.mp d h0 h1) (pair_symm l r) sJ
    (fun v w hv hw e => Finset.disjoint_left.mp d hv (F.inner v w e ▸ hw)) hl hr).congr ?_
  intro v
  exact Finset.mem_union.symm

omit [DecidableEq I] in
theorem empty (sJ : F.J.Symm) (t : Shape) : F.feasible t ∅ :=
  Shape.empty sJ (fun _ h => Finset.notMem_empty _ h) t

end Tasks

/-- Units can be distributed one per leaf. -/
theorem units_feasible [DecidableEq I] : ∀ (t : Shape) (U : Finset I), U.card ≤ t.cap → (units I).feasible t U
  | .leaf, U, h => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
    · rw [Finset.card_eq_zero.mp h]
      exact (units I).empty units_symm _
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
      exact Leaf.unit i
  | .fork l r, U, h => by
    classical
    obtain ⟨A, hA, cA⟩ := Finset.exists_subset_card_eq (s := U) (min_le_left U.card l.cap)
    have hB : (U \ A).card ≤ r.cap := by
      rw [Finset.card_sdiff_of_subset hA, cA]
      change U.card ≤ l.cap + r.cap at h
      omega
    have e := (units I).join units_symm Finset.disjoint_sdiff
      (units_feasible l A (cA ▸ min_le_right _ _)) (units_feasible r _ hB)
    rwa [Finset.union_sdiff_of_subset hA] at e

/-! ## A single item -/

theorem body_out (h a : Bool) :
    (if a then auxPaint h else paint h) ≠ 4 ∧ (if a then auxPaint h else paint h) ≠ 5 := by
  revert h a; decide

theorem job_out (c : Option Bool) : c.elim 5 paint ≠ 4 ∧ (c.elim 5 paint = 5 → c = none) := by
  revert c; decide

theorem output_four {A : Board} {J : Jobs} {u : Vertex A J} (h : output u = 4) :
    ∃ w, u = .wall w := by
  rcases u with x | w | v
  · exact absurd h (body_out _ _).1
  · exact ⟨w, rfl⟩
  · exact absurd h (job_out _).1

theorem output_five {A : Board} {J : Jobs} {u : Vertex A J} (h : output u = 5) :
    ∃ v, u = .job v ∧ J.col v = none := by
  rcases u with x | w | v
  · exact absurd h (body_out _ _).2
  · have h' : (4 : Color) = 5 := h
    exact absurd h' (by decide)
  · exact ⟨v, rfl, (job_out _).2 h⟩

namespace Item
variable {n : I → ℕ} (pos : ∀ i, 0 < n i)

theorem symm : (tasks n pos).J.Symm := by
  rintro (⟨i, p, c⟩ | i) (⟨j, q, d⟩ | j) e
  · obtain ⟨h1, h2, h3⟩ := e
    refine ⟨h1.symm, h2.symm, ?_⟩
    cases c <;> cases d <;> simp_all [Shade.touch]
  · exact e
  · exact e
  · exact e.elim

/-- Labels with the hub on the seventh label. -/
def hubLab {A : Board} : Vertex A (tasks n pos).J → Label
  | .body x => Fin.castSucc (output (A := A) (J := (tasks n pos).J) (.body x))
  | .wall _ => 4
  | .job (.arm i p c) => Fin.castSucc (output (A := A) (J := (tasks n pos).J) (.job (.arm i p c)))
  | .job (.hub _) => 6

/-- A single item fits in every tree with enough leaves. -/
theorem single [DecidableEq I] (i : I) {t : Shape} (h : n i ≤ t.cap) :
    (tasks n pos).feasible t {i} := by
  have sym := Vertex.adj_symm (Shape.board_symm t) (symm pos)
  let V := Vertex t.board (tasks n pos).J
  let hub : V := .job (.hub i)
  have g := units_feasible (I := Fin (n i)) t Finset.univ (by simpa using h)
  let R : V → Prop := fun u => keep ((tasks n pos).active {i}) u ∧ u ≠ hub
  have p : Good (Vertex.adj (A := t.board) (J := (tasks n pos).J)) R output := by
    refine Possible.push g (f := arms pos i) ?_ (fun x y _ _ => arms_adj pos i x y) ?_
    · rintro (x | w | (⟨j, q, c⟩ | j)) ⟨hk, hne⟩
      · exact ⟨.body x, trivial, rfl⟩
      · exact ⟨.wall w, trivial, rfl⟩
      · have : j = i := Finset.mem_singleton.mp hk
        subst this
        exact ⟨.job (q, c), Finset.mem_univ _, rfl⟩
      · have : j = i := Finset.mem_singleton.mp hk
        subst this
        exact absurd rfl hne
    · intro x y _ _ e
      simp only [Function.comp, arms_out]
      exact e
  have t1 : Tree (Vertex.adj (A := t.board) (J := (tasks n pos).J)) R
      (fun u => Fin.castSucc (output u)) := p.recolor (fun x y _ _ e => by rw [e])
  have lab_R (u : V) (hu : R u) : hubLab pos u = Fin.castSucc (output u) := by
    rcases u with x | w | (⟨j, q, c⟩ | j)
    · rfl
    · rfl
    · rfl
    · have : j = i := Finset.mem_singleton.mp hu.1
      subst this
      exact absurd rfl hu.2
  have t2 : Tree (Vertex.adj (A := t.board) (J := (tasks n pos).J)) R (hubLab pos) :=
    t1.congr (fun _ => Iff.rfl) (fun u hu => (lab_R u hu).symm)
  have fresh (x : V) (hx : R x) : hubLab pos x ≠ hubLab pos hub := by
    rw [lab_R x hx]
    exact Fin.castSucc_ne_last _
  have t3 := Tree.add sym t2 hub (fun h => h.2 rfl) fresh (by
    intro x hx e u hu eu
    rw [lab_R x hx, lab_R u hu] at eu
    have eo := Fin.castSucc_injective _ eu
    rcases x with x | w | (⟨j, q, c⟩ | j)
    · exact e.elim
    · obtain ⟨w', rfl⟩ := output_four (eo.trans rfl)
      exact fun h => by cases h
    · obtain ⟨_, rfl⟩ := e
      obtain ⟨v, rfl, hv⟩ := output_five (eo.trans rfl)
      rcases v with ⟨j', q', c'⟩ | j'
      · have hj : j' = i := Finset.mem_singleton.mp hu.1
        refine ⟨hj.symm, ?_⟩
        cases c' <;> first | rfl | exact absurd hv (Option.some_ne_none _)
      · exact absurd hv (Option.some_ne_none _)
    · exact e.elim)
  have t4 := t3.map (fun u => Fin.castSucc (output u)) (by
    intro x y hx hy e
    rcases hx with hx | rfl <;> rcases hy with hy | rfl
    · rw [lab_R x hx, lab_R y hy] at e
      exact e
    · rw [lab_R x hx] at e
      exact absurd e (Fin.castSucc_ne_last _)
    · rw [lab_R y hy] at e
      exact absurd e.symm (Fin.castSucc_ne_last _)
    · rfl)
  refine ⟨_, t4.congr (fun u => ?_) (fun _ _ => rfl), fun x y _ _ e => Fin.castSucc_injective _ e⟩
  constructor
  · intro hk
    by_cases hu : u = hub
    · exact .inr hu
    · exact .inl ⟨hk, hu⟩
  · rintro (hu | rfl)
    · exact hu.1
    · exact Finset.mem_singleton_self i

end Item

/-! ## Packings -/

/-- Disjoint rooted subtrees, one for each item, each with enough leaves. -/
inductive Place [DecidableEq I] (n : I → ℕ) : Shape → Finset I → Prop
  | empty (t : Shape) : Place n t ∅
  | single (t : Shape) (i : I) (h : n i ≤ t.cap) : Place n t {i}
  | fork {l r : Shape} {A B : Finset I} (d : Disjoint A B) (a : Place n l A) (b : Place n r B) :
      Place n (.fork l r) (A ∪ B)

namespace Item
variable [DecidableEq I] {n : I → ℕ} (pos : ∀ i, 0 < n i)

theorem of_place {t : Shape} {U : Finset I} (h : Place n t U) : (tasks n pos).feasible t U := by
  induction h with
  | empty t => exact (tasks n pos).empty (symm pos) t
  | single t i h => exact single pos i h
  | fork d _ _ ia ib => exact (tasks n pos).join (symm pos) d ia ib

theorem place_small {t : Shape} {U : Finset I} (h : (tasks n pos).feasible t U)
    (c : U.card ≤ 1) : Place n t U := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp c with c | c
  · rw [Finset.card_eq_zero.mp c]
    exact .empty t
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp c
    exact .single t i (bound pos i (Finset.mem_singleton_self i) h)

/-- The converse of the construction: feasible items are packed. -/
theorem place {t : Shape} {U : Finset I} (h : (tasks n pos).feasible t U) : Place n t U := by
  induction t generalizing U with
  | leaf => exact place_small pos h ((tasks n pos).leaf h)
  | fork l r il ir =>
    by_cases many : 1 < U.card
    · obtain ⟨A, B, e, x, y⟩ := (tasks n pos).fork h many
      have d : Disjoint A B := by
        rw [← Finset.disjoint_val]
        exact (Multiset.nodup_add.mp (e ▸ U.nodup)).2.2
      have hU : U = A ∪ B := by
        ext v
        rw [Finset.mem_union, ← Finset.mem_val, e, Multiset.mem_add]
        rfl
      rw [hU]
      exact .fork d (il x) (ir y)
    · exact place_small pos h (by omega)

theorem feasible_iff {t : Shape} {U : Finset I} :
    (tasks n pos).feasible t U ↔ Place n t U := ⟨place pos, of_place pos⟩

end Item

end Lax334601Proofs.CW7
