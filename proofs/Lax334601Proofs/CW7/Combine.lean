import Lax334601Proofs.CW7.Glue

/-! Combining feasible collections of the two children at an internal node.
The labels after the first union are `P₀ P₁ Q₀ Q₁ W₀ W₁ C`, numbered from zero,
where `Pᵢ` collects the red vertices of child `i` and the auxiliary red vertices
of the other child, and likewise for `Qᵢ` with blue. -/

namespace Lax334601Proofs.CW7.Branch
set_option autoImplicit false
open Vertex Classical

variable {a : Bool → Board} {J : Jobs}

/-- The label of a child output after the first union. -/
def code (i : Bool) (c : Color) : Label :=
  match i, c.val with
  | false, 0 => 0 | false, 1 => 2 | false, 2 => 1 | false, 3 => 3 | false, 4 => 4
  | true, 0 => 1 | true, 1 => 3 | true, 2 => 0 | true, 3 => 2 | true, 4 => 5
  | _, _ => 6

/-- The output of a job vertex. -/
def jcol (J : Jobs) (v : J.V) : Color := (J.col v).elim 5 paint

theorem code_cases (i : Bool) (c : Color) : (code i c = code i 0 ∨ code i c = code i 1) ↔
    c = 0 ∨ c = 1 := by
  revert i c; decide

theorem code_other (i : Bool) (c : Color) : (code (!i) c = code i 0 ∨ code (!i) c = code i 1) ↔
    c = 2 ∨ c = 3 := by
  revert i c; decide

theorem code_wall (i j : Bool) (c : Color) : code j c = code i 4 ↔ j = i ∧ c = 4 := by
  revert i j c; decide

theorem jcol_cases (v : J.V) : jcol J v = 5 ∧ J.col v = none ∨
    (jcol J v = 0 ∨ jcol J v = 1) ∧ J.col v ≠ none := by
  unfold jcol
  cases J.col v with
  | none => simp
  | some b => cases b <;> simp [paint]

theorem body_output (A : Board) (x : A.B) :
    (output (A := A) (J := J) (.body x) = 0 ∨ output (A := A) (J := J) (.body x) = 1) ∧
      A.aux x = false ∨
    (output (A := A) (J := J) (.body x) = 2 ∨ output (A := A) (J := J) (.body x) = 3) ∧
      A.aux x = true := by
  simp only [output]
  cases A.aux x <;> cases A.hue x <;> simp [paint, auxPaint]

variable (S0 S1 : J.V → Prop)

/-- The labels after the first union. -/
noncomputable def lab1 : V a J → Label
  | .body (.old i x) => code i (output (A := a i) (J := J) (.body x))
  | .body (.x _) => 0
  | .body (.d _) => 0
  | .body .z => 0
  | .body .e => 0
  | .wall ⟨i, _⟩ => code i 4
  | .job v => code (decide (S1 v)) (jcol J v)

/-- The vertices coming from child `i`. -/
def inside (i : Bool) (S : J.V → Prop) : V a J → Prop
  | .body (.old j _) => j = i
  | .body (.x _) => False
  | .body (.d _) => False
  | .body .z => False
  | .body .e => False
  | .wall ⟨j, _⟩ => j = i
  | .job v => S v

def side (i : Bool) : J.V → Prop := if i then S1 else S0

def first : V a J → Prop := fun u => inside false S0 u ∨ inside true S1 u

def path : V a J → Prop
  | .body (.x _) => True
  | .body (.d _) => True
  | _ => False

def q2 (c : Label) : Label := if c = 3 then 2 else c
def q4 (c : Label) : Label := if c = 1 then 0 else c
def q6 (c : Label) : Label := if c = 5 then 4 else c
def q8 (c : Label) : Label := if c = 1 then 2 else c

noncomputable def lab2 : V a J → Label
  | .body (.old i x) => q2 (lab1 (a := a) S1 (.body (.old i x)))
  | .body (.x i) => if i then 1 else 0
  | .body (.d _) => 3
  | .body .z => 1
  | .body .e => 5
  | .wall w => q2 (lab1 (a := a) S1 (.wall w))
  | .job v => q2 (lab1 (a := a) S1 (.job v))

noncomputable def lab4 : V a J → Label
  | .body .z => 1
  | .body .e => 5
  | .body (.old i x) => q4 (lab2 (a := a) S1 (.body (.old i x)))
  | .body (.x i) => q4 (lab2 (a := a) S1 (.body (.x i)))
  | .body (.d i) => q4 (lab2 (a := a) S1 (.body (.d i)))
  | .wall w => q4 (lab2 (a := a) S1 (.wall w))
  | .job v => q4 (lab2 (a := a) S1 (.job v))

noncomputable def lab6 : V a J → Label
  | .body .e => 5
  | .body .z => q6 (lab4 (a := a) S1 (.body .z))
  | .body (.old i x) => q6 (lab4 (a := a) S1 (.body (.old i x)))
  | .body (.x i) => q6 (lab4 (a := a) S1 (.body (.x i)))
  | .body (.d i) => q6 (lab4 (a := a) S1 (.body (.d i)))
  | .wall w => q6 (lab4 (a := a) S1 (.wall w))
  | .job v => q6 (lab4 (a := a) S1 (.job v))

noncomputable def lab8 (u : V a J) : Label := q8 (lab6 (a := a) S1 u)

variable {S0 S1}
variable (disj : ∀ v, S0 v → S1 v → False)
include disj

theorem lab1_job {i : Bool} {v : J.V} (h : side S0 S1 i v) :
    lab1 (a := a) S1 (.job v) = code i (jcol J v) := by
  cases i
  · have : ¬ S1 v := fun g => disj v h g
    simp [lab1, this]
  · simp only [side, if_true] at h
    simp [lab1, h]

omit disj in
theorem first_cases {u : V a J} (h : first S0 S1 u) :
    (∃ i x, u = old i x) ∨ (∃ i w, u = wall i w) ∨ (∃ i v, side S0 S1 i v ∧ u = job v) := by
  rcases u with (⟨i, x⟩ | _ | _ | _ | _) | ⟨i, w⟩ | v
  · exact .inl ⟨i, x, rfl⟩
  all_goals (try simp [first, inside] at h)
  · exact .inr (.inl ⟨i, w, rfl⟩)
  · rcases h with h | h
    · exact .inr (.inr ⟨false, v, h, rfl⟩)
    · exact .inr (.inr ⟨true, v, h, rfl⟩)

/-- A present vertex with the label `Pᵢ` or `Qᵢ` sees the entire clock of the
other child. -/
theorem first_sees {u : V a J} (hu : first S0 S1 u) {i : Bool}
    (hl : lab1 S1 u = code i 0 ∨ lab1 S1 u = code i 1) (w : (a (!i)).W) :
    Adj u (wall (!i) w) := by
  rcases first_cases hu with ⟨j, x, rfl⟩ | ⟨j, w', rfl⟩ | ⟨j, v, hv, rfl⟩
  · change code j _ = _ ∨ code j _ = _ at hl
    by_cases e : j = i
    · subst j
      rw [code_cases] at hl
      rcases body_output (J := J) (a i) x with ⟨_, g⟩ | ⟨h, _⟩
      · exact (old_other i x w).mpr g
      · exact (by rcases hl with hl | hl <;> rcases h with h | h <;> simp_all)
    · have e' : j = !i := by cases i <;> cases j <;> simp_all
      subst j
      rw [code_other] at hl
      rcases body_output (J := J) (a (!i)) x with ⟨h, _⟩ | ⟨_, g⟩
      · exact (by rcases hl with hl | hl <;> rcases h with h | h <;> simp_all)
      · exact (old_wall (!i) x w).mpr ((a (!i)).clean x g w)
  · change code j 4 = _ ∨ code j 4 = _ at hl
    have k : ∀ i j : Bool, ¬ (code j 4 = code i 0 ∨ code j 4 = code i 1) := by decide
    exact (k i j hl).elim
  · rw [lab1_job disj hv] at hl
    rcases jcol_cases (J := J) v with ⟨h5, _⟩ | ⟨_, hc⟩
    · rw [h5] at hl
      have k : ∀ i j : Bool, ¬ (code j 5 = code i 0 ∨ code j 5 = code i 1) := by decide
      exact (k i j hl).elim
    · exact hc

theorem first_sees' {u : V a J} (hu : first S0 S1 u) {i : Bool}
    (hl : lab1 S1 u = code i 0 ∨ lab1 S1 u = code i 1) (w : (a (!i)).W) :
    Adj (wall (!i) w) u := by
  have h := first_sees disj hu hl w
  rcases first_cases hu with ⟨j, x, rfl⟩ | ⟨j, w', rfl⟩ | ⟨j, v, hv, rfl⟩
  · exact h
  · exact fun e => h e.symm
  · exact h

theorem first_wall {u : V a J} (hu : first S0 S1 u) {i : Bool} (hl : lab1 S1 u = code i 4) :
    ∃ w, u = wall i w := by
  rcases first_cases hu with ⟨j, x, rfl⟩ | ⟨j, w', rfl⟩ | ⟨j, v, hv, rfl⟩
  · change code j _ = _ at hl
    rw [code_wall] at hl
    rcases body_output (J := J) (a j) x with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rcases h with h | h <;> simp_all
  · change code j 4 = _ at hl
    rw [code_wall] at hl
    obtain ⟨rfl, _⟩ := hl
    exact ⟨w', rfl⟩
  · rw [lab1_job disj hv, code_wall] at hl
    rcases jcol_cases (J := J) v with ⟨h, _⟩ | ⟨h, _⟩
    · simp_all
    · rcases h with h | h <;> simp_all


omit disj in
theorem lab2_first {u : V a J} (h : first S0 S1 u) : lab2 S1 u = q2 (lab1 S1 u) := by
  rcases u with (⟨i, x⟩ | _ | _ | _ | _) | ⟨i, w⟩ | v <;> simp_all [first, inside, lab2]

omit disj in
theorem lab4_path {u : V a J} (h : first S0 S1 u ∨ path u) : lab4 S1 u = q4 (lab2 S1 u) := by
  rcases u with (⟨i, x⟩ | _ | _ | _ | _) | ⟨i, w⟩ | v <;> simp_all [first, inside, path, lab4]

omit disj in
theorem lab6_z {u : V a J} (h : (first S0 S1 u ∨ path u) ∨ u = zz) :
    lab6 S1 u = q6 (lab4 S1 u) := by
  rcases u with (⟨i, x⟩ | _ | _ | _ | _) | ⟨i, w⟩ | v
  all_goals first | rfl | (exfalso; simp [first, inside, path, zz] at h; cases h)

/-- The adjacent pairs between the two children. -/
theorem cross_shapes (apart : ∀ v w, S0 v → S1 w → ¬ J.edge v w) {x y : V a J}
    (hx : inside false S0 x) (hy : inside true S1 y) (e : Adj x y) :
    (∃ w, y = wall true w ∧ (lab1 S1 x = code false 0 ∨ lab1 S1 x = code false 1)) ∨
    (∃ w, x = wall false w ∧ (lab1 S1 y = code true 0 ∨ lab1 S1 y = code true 1)) ∨
    (∃ w w', x = wall false w ∧ y = wall true w') := by
  rcases x with (⟨i, x⟩ | _ | _ | _ | _) | ⟨i, w⟩ | v <;> simp only [inside] at hx <;>
    rcases y with (⟨j, y⟩ | _ | _ | _ | _) | ⟨j, w'⟩ | v' <;> simp only [inside] at hy <;>
    (try subst hx) <;> (try subst hy)
  · obtain ⟨h, _⟩ := e
    exact absurd h (by decide)
  · left
    refine ⟨w', rfl, ?_⟩
    have g : (a false).aux x = false := (old_other (J := J) false x w').mp e
    change code false _ = _ ∨ code false _ = _
    rw [code_cases]
    rcases body_output (J := J) (a false) x with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · simp_all
  · exact e.elim
  · right; left
    refine ⟨w, rfl, ?_⟩
    have g : (a true).aux y = false := (other_old (J := J) false y w).mp e
    change code true _ = _ ∨ code true _ = _
    rw [code_cases]
    rcases body_output (J := J) (a true) y with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · simp_all
  · exact .inr (.inr ⟨w, w', rfl, rfl⟩)
  · right; left
    refine ⟨w, rfl, ?_⟩
    rw [lab1_job disj (i := true) hy]
    rcases jcol_cases (J := J) v' with ⟨_, h⟩ | ⟨h, _⟩
    · exact absurd h e
    · rcases h with h | h <;> simp [h, code]
  · exact e.elim
  · left
    refine ⟨w', rfl, ?_⟩
    rw [lab1_job disj (i := false) hx]
    rcases jcol_cases (J := J) v with ⟨_, h⟩ | ⟨h, _⟩
    · exact absurd h e
    · rcases h with h | h <;> simp [h, code]
  · exact (apart v v' hx hy e).elim

omit disj in
theorem code_facts : (∀ i j : Bool, code i 0 ≠ code j 4) ∧ (∀ j : Bool, (3 : Label) ≠ code j 4) ∧
    (∀ i i' : Bool, code i' 0 = code i 0 → i' = i) ∧ (∀ i : Bool, (3 : Label) ≠ code i 0) := by
  decide

omit disj in
theorem q2_wall {c : Label} {i : Bool} : q2 c = code i 4 ↔ c = code i 4 := by
  revert c i; decide
omit disj in
theorem q2_low {c : Label} {i : Bool} : q2 c = code i 0 ↔ c = code i 0 := by
  revert c i; decide

omit disj in
theorem qq4 (c : Label) : q4 (q2 c) = 4 ↔ c = code false 4 := by revert c; decide
omit disj in
theorem qq1 (c : Label) : q4 (q2 c) ≠ 1 := by revert c; decide
omit disj in
theorem qqq1 (c : Label) : q6 (q4 (q2 c)) ≠ 1 := by revert c; decide
omit disj in
theorem qqq4 (c : Label) : q6 (q4 (q2 c)) = 4 ↔ c = code false 4 ∨ c = code true 4 := by
  revert c; decide
omit disj in
theorem q6_ne5 (c : Label) : q6 c ≠ 5 := by revert c; decide

/-- Reading the final output from the last labels. -/
def gout (c : Label) : Color :=
  match c.val with
  | 2 => 1 | 3 => 2 | 4 => 4 | 5 => 3 | 6 => 5 | _ => 0

omit disj in
theorem output_lab8 (u : V a J) : output (A := board a) (J := J) u = gout (lab8 S1 u) := by
  rcases u with ((⟨i, x⟩ | i | i | _ | _) | ⟨i, w⟩ | v)
  · change paint ((a i).hue x) = gout (q8 (q6 (q4 (q2 (code i
      (if (a i).aux x then auxPaint ((a i).hue x) else paint ((a i).hue x)))))))
    generalize (a i).aux x = p
    generalize (a i).hue x = q
    clear x
    revert i p q; decide
  · cases i <;> rfl
  · cases i <;> rfl
  · rfl
  · rfl
  · cases i <;> rfl
  · change jcol J v = gout (q8 (q6 (q4 (q2 (code (decide (S1 v)) (jcol J v))))))
    generalize decide (S1 v) = s
    unfold jcol
    cases J.col v with
    | none => cases s <;> rfl
    | some b => cases b <;> cases s <;> rfl

/-- Combining the children. -/
theorem combine (sa : ∀ i, (a i).Symm) (sJ : J.Symm)
    (apart : ∀ v w, S0 v → S1 w → ¬ J.edge v w)
    (g0 : Feasible (a false) J S0) (g1 : Feasible (a true) J S1) :
    Feasible (board a) J (fun v => S0 v ∨ S1 v) := by
  have sym : ∀ x y : V a J, Adj x y → Adj y x := Vertex.adj_symm (board_symm sa) sJ
  -- the two children
  have tc (i : Bool) : Tree Adj (inside (a := a) i (side S0 S1 i)) (lab1 S1) := by
    have g : Feasible (a i) J (side S0 S1 i) := by cases i; exact g0; exact g1
    refine Possible.recolor (c := lab1 S1) ?_ (fun _ _ _ _ e => e)
    refine Possible.push (f := take a i) g ?_ (fun x y _ _ => take_adj i x y) ?_
    · rintro ((⟨j, x⟩ | _ | _ | _ | _) | ⟨j, w⟩ | v) h <;> simp only [inside] at h
      · subst h; exact ⟨.body x, trivial, rfl⟩
      · subst h; exact ⟨.wall w, trivial, rfl⟩
      · exact ⟨.job v, h, rfl⟩
    · have val (x : Vertex (a i) J) (hx : keep (side S0 S1 i) x) :
          lab1 S1 (take a i x) = code i (output x) := by
        rcases x with x | w | v
        · rfl
        · rfl
        · exact lab1_job disj hx
      intro x y hx hy e
      simp only [Function.comp, val x hx, val y hy, e]
  have t1 : Tree (Adj (a := a) (J := J)) (first S0 S1) (lab1 S1) := by
    refine Tree.glue sym (tc false) (tc true) ?_ ?_
    · rintro ((⟨j, x⟩ | _ | _ | _ | _) | ⟨j, w⟩ | v) h h' <;> simp only [inside] at h h'
      · exact absurd (h.symm.trans h') (by decide)
      · exact absurd (h.symm.trans h') (by decide)
      · exact disj v h h'
    · intro x y hx hy e
      rcases cross_shapes disj apart hx hy e with ⟨w, rfl, hl⟩ | ⟨w, rfl, hl⟩ | ⟨w, w', rfl, rfl⟩
      · refine ⟨fun h => ?_, fun u v hu hv eu ev => ?_⟩
        · change _ = code true 4 at h
          rcases hl with hl | hl <;> rw [hl] at h <;> exact absurd h (by decide)
        · obtain ⟨w2, rfl⟩ := first_wall disj hv (i := true) ev
          exact first_sees disj hu (i := false) (eu ▸ hl) w2
      · refine ⟨fun h => ?_, fun u v hu hv eu ev => ?_⟩
        · change code false 4 = _ at h
          rcases hl with hl | hl <;> rw [hl] at h <;> exact absurd h (by decide)
        · obtain ⟨w2, rfl⟩ := first_wall disj hu (i := false) eu
          exact first_sees' disj hv (i := true) (ev ▸ hl) w2
      · refine ⟨show code false 4 ≠ code true 4 from by decide, fun u v hu hv eu ev => ?_⟩
        obtain ⟨w2, rfl⟩ := first_wall disj hu (i := false) eu
        obtain ⟨w3, rfl⟩ := first_wall disj hv (i := true) ev
        change (⟨false, w2⟩ : Wall a) ≠ ⟨true, w3⟩
        simp
  -- merge Q₁ into Q₀ and add the path
  have t2 : Tree (Adj (a := a) (J := J)) (first S0 S1) (lab2 S1) :=
    t1.map _ fun x y hx hy e => by rw [lab2_first hx, lab2_first hy, e]
  let f : V a J → Label
    | .body (.x i) => if i then 1 else 0
    | .body (.d i) => if i then 3 else 2
    | _ => 0
  have tp : Tree (Adj (a := a) (J := J)) (path (a := a) (J := J)) (lab2 S1) := by
    refine Tree.small (f := f) ?_ _
    rintro ((_ | i | i | _ | _) | _ | _) ((_ | j | j | _ | _) | _ | _) hx hy e <;>
      simp only [path] at hx hy <;> simp only [f] at e <;>
      (cases i <;> cases j <;> first | rfl | exact absurd e (by decide))
  have path_lab {v : V a J} (hv : path v) :
      (∃ i, v = xx i ∧ lab2 S1 v = code i 0) ∨ (∃ i, v = dd i ∧ lab2 S1 v = 3) := by
    rcases v with ((_ | i | i | _ | _) | _ | _) <;> simp only [path] at hv
    · exact .inl ⟨i, rfl, by cases i <;> rfl⟩
    · exact .inr ⟨i, rfl, rfl⟩
  have t3 : Tree (Adj (a := a) (J := J)) (fun u => first S0 S1 u ∨ path u) (lab2 S1) := by
    refine Tree.glue sym t2 tp ?_ ?_
    · rintro ((⟨j, x⟩ | _ | _ | _ | _) | ⟨j, w⟩ | v) h h' <;>
        simp_all [first, inside, path]
    · intro x y hx hy e
      rcases first_cases hx with ⟨j, x', rfl⟩ | ⟨j, w, rfl⟩ | ⟨j, v, _, rfl⟩
      · rcases path_lab hy with ⟨i, rfl, _⟩ | ⟨i, rfl, _⟩ <;> exact e.elim
      · have lw : lab2 S1 (wall j w) = code j 4 := by
          rw [lab2_first hx]; exact q2_wall.mpr rfl
        have walls {u : V a J} (hu : first S0 S1 u ∨ path u) (eu : lab2 S1 u = code j 4) :
            ∃ w, u = wall j w := by
          rcases hu with hu | hu
          · rw [lab2_first hu, q2_wall] at eu
            exact first_wall disj hu eu
          · rcases path_lab hu with ⟨i, rfl, h⟩ | ⟨i, rfl, h⟩ <;> rw [h] at eu
            · exact absurd eu (code_facts.1 i j)
            · exact absurd eu (code_facts.2.1 j)
        rcases path_lab hy with ⟨i, rfl, li⟩ | ⟨i, rfl, li⟩
        · have ji : j = !i := by
            change i ≠ j at e
            cases i <;> cases j <;> simp_all
          subst ji
          refine ⟨by rw [lw, li]; exact fun h => code_facts.1 i (!i) h.symm,
            fun u v hu hv eu ev => ?_⟩
          rw [lw] at eu
          rw [li] at ev
          obtain ⟨w', rfl⟩ := walls hu eu
          rcases hv with hv | hv
          · rw [lab2_first hv, q2_low] at ev
            exact first_sees' disj hv (.inl ev) w'
          · rcases path_lab hv with ⟨i', rfl, h⟩ | ⟨i', rfl, h⟩
            · rw [h] at ev
              have : i' = i := code_facts.2.2.1 i i' ev
              subst this
              change i' ≠ !i'
              cases i' <;> decide
            · rw [h] at ev; exact absurd ev (code_facts.2.2.2 i)
        · refine ⟨by rw [lw, li]; exact fun h => code_facts.2.1 j h.symm,
            fun u v hu hv eu ev => ?_⟩
          rw [lw] at eu
          rw [li] at ev
          obtain ⟨w', rfl⟩ := walls hu eu
          rcases hv with hv | hv
          · rw [lab2_first hv] at ev
            exact absurd ev (by unfold q2; split_ifs <;> simp_all)
          · rcases path_lab hv with ⟨i', rfl, h⟩ | ⟨i', rfl, h⟩
            · rw [h] at ev; exact absurd ev.symm (code_facts.2.2.2 i')
            · trivial
      · rcases path_lab hy with ⟨i, rfl, _⟩ | ⟨i, rfl, _⟩ <;> exact e.elim
  -- merge P₁ into P₀ and add z
  have t4 : Tree (Adj (a := a) (J := J)) (fun u => first S0 S1 u ∨ path u) (lab4 S1) :=
    t3.map _ fun x y hx hy e => by rw [lab4_path hx, lab4_path hy, e]
  -- add z
  have path4 {v : V a J} (hv : path v) : lab4 S1 v = 0 ∨ lab4 S1 v = 3 := by
    rw [lab4_path (S0 := S0) (.inr hv)]
    rcases path_lab hv with ⟨i, rfl, h⟩ | ⟨i, rfl, h⟩ <;> rw [h]
    · left; cases i <;> rfl
    · right; rfl
  have first4 {u : V a J} (hu : first S0 S1 u) : lab4 S1 u = q4 (q2 (lab1 S1 u)) := by
    rw [lab4_path (.inl hu), lab2_first hu]
  have tz : Tree (Adj (a := a) (J := J)) (fun u => u = zz) (lab4 S1) := Tree.single _ _
  have t5 : Tree (Adj (a := a) (J := J)) (fun u => (first S0 S1 u ∨ path u) ∨ u = zz)
      (lab4 S1) := by
    refine Tree.glue sym t4 tz ?_ ?_
    · rintro u h rfl; simp [first, inside, path] at h
    · intro x y hx hy e
      subst hy
      have hw : ∃ w, x = wall false w := by
        rcases hx with hx | hx
        · rcases first_cases hx with ⟨j, x', rfl⟩ | ⟨j, w, rfl⟩ | ⟨j, v, _, rfl⟩
          · exact e.elim
          · change j = false at e; subst e; exact ⟨w, rfl⟩
          · exact e.elim
        · rcases path_lab hx with ⟨i, rfl, _⟩ | ⟨i, rfl, _⟩ <;> exact e.elim
      obtain ⟨w, rfl⟩ := hw
      have lw : lab4 S1 (wall false w) = 4 := by
        rw [first4 (hx.resolve_right (by simp [path]))]; rfl
      have lz : lab4 S1 (zz (a := a) (J := J)) = 1 := rfl
      refine ⟨by rw [lw, lz]; decide, fun u v hu hv eu ev => ?_⟩
      rw [lw] at eu
      rw [lz] at ev
      have hu' : ∃ w, u = wall false w := by
        rcases hu with (hu | hu) | rfl
        · rw [first4 hu, qq4] at eu
          exact first_wall disj hu (i := false) eu
        · rcases path4 hu with h | h <;> rw [h] at eu <;> exact absurd eu (by decide)
        · exact absurd (lz.symm.trans eu) (by decide)
      have hv' : v = zz := by
        rcases hv with (hv | hv) | rfl
        · rw [first4 hv] at ev; exact absurd ev (qq1 _)
        · rcases path4 hv with h | h <;> rw [h] at ev <;> exact absurd ev (by decide)
        · rfl
      obtain ⟨w', rfl⟩ := hu'
      subst hv'
      rfl
  -- merge the clocks and add e
  have t6 : Tree (Adj (a := a) (J := J)) (fun u => (first S0 S1 u ∨ path u) ∨ u = zz)
      (lab6 S1) :=
    t5.map _ fun x y hx hy e => by rw [lab6_z hx, lab6_z hy, e]
  have te : Tree (Adj (a := a) (J := J)) (fun u => u = ee) (lab6 S1) := Tree.single _ _
  have six {u : V a J} (hu : (first S0 S1 u ∨ path u) ∨ u = zz) :
      (first S0 S1 u ∧ lab6 S1 u = q6 (q4 (q2 (lab1 S1 u)))) ∨
      (lab6 S1 u = 0 ∨ lab6 S1 u = 3) ∨ (u = zz ∧ lab6 S1 u = 1) := by
    rw [lab6_z hu]
    rcases hu with (hu | hu) | rfl
    · exact .inl ⟨hu, by rw [first4 hu]⟩
    · rcases path4 hu with h | h <;> rw [h] <;> simp [q6]
    · exact .inr (.inr ⟨rfl, rfl⟩)
  have t7 : Tree (Adj (a := a) (J := J))
      (fun u => ((first S0 S1 u ∨ path u) ∨ u = zz) ∨ u = ee) (lab6 S1) := by
    refine Tree.glue sym t6 te ?_ ?_
    · rintro u h rfl; simp [first, inside, path, zz, ee] at h; cases h
    · intro x y hx hy e
      subst hy
      have le : lab6 S1 (ee (a := a) (J := J)) = 5 := rfl
      have only5 {v : V a J} (hv : ((first S0 S1 v ∨ path v) ∨ v = zz) ∨ v = ee)
          (ev : lab6 S1 v = 5) : v = ee := by
        rcases hv with hv | rfl
        · rw [lab6_z hv] at ev; exact absurd ev (q6_ne5 _)
        · rfl
      rcases hx with (hx | hx) | rfl
      · rcases first_cases hx with ⟨j, x', rfl⟩ | ⟨j, w, rfl⟩ | ⟨j, v, _, rfl⟩
        · exact e.elim
        · have lw : lab6 S1 (wall j w) = 4 := by
            rw [lab6_z (.inl (.inl hx)), first4 hx]; cases j <;> rfl
          refine ⟨by rw [lw, le]; decide, fun u v hu hv eu ev => ?_⟩
          rw [lw] at eu
          rw [le] at ev
          obtain rfl := only5 hv ev
          rcases hu with hu | rfl
          · rcases six hu with ⟨hu, h⟩ | (h | h) | ⟨_, h⟩ <;> rw [h] at eu
            · rcases (qqq4 _).mp eu with g | g
              · obtain ⟨w', rfl⟩ := first_wall disj hu (i := false) g; trivial
              · obtain ⟨w', rfl⟩ := first_wall disj hu (i := true) g; trivial
            all_goals exact absurd eu (by decide)
          · exact absurd (le.symm.trans eu) (by decide)
        · exact e.elim
      · rcases path_lab hx with ⟨i, rfl, _⟩ | ⟨i, rfl, _⟩ <;> exact e.elim
      · have lz : lab6 S1 (zz (a := a) (J := J)) = 1 := rfl
        refine ⟨by rw [lz, le]; decide, fun u v hu hv eu ev => ?_⟩
        rw [lz] at eu
        rw [le] at ev
        obtain rfl := only5 hv ev
        rcases hu with hu | rfl
        · rcases six hu with ⟨hu, h⟩ | (h | h) | ⟨rfl, _⟩
          · rw [h] at eu; exact absurd eu (qqq1 _)
          · rw [h] at eu; exact absurd eu (by decide)
          · rw [h] at eu; exact absurd eu (by decide)
          · trivial
        · exact absurd (le.symm.trans eu) (by decide)
  have t8 : Tree (Adj (a := a) (J := J)) (keep (fun v => S0 v ∨ S1 v)) (lab8 S1) := by
    refine (t7.map (lab8 S1) fun x y _ _ e => by simp only [lab8, e]).congr ?_ (fun _ _ => rfl)
    rintro ((⟨i, x⟩ | i | i | _ | _) | ⟨i, w⟩ | v)
    · simp only [keep, first, inside, true_iff]
      cases i <;> simp
    all_goals simp [keep, first, inside, path, zz, ee]
  refine ⟨lab8 S1, t8, fun x y _ _ e => ?_⟩
  rw [output_lab8 x, output_lab8 y, e]

end Lax334601Proofs.CW7.Branch
