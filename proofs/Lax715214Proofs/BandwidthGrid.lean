import Mathlib.Data.Fin.Basic

namespace Lax715214Proofs.BandwidthGrid

/-- A row of accumulated variables. A true entry needs a true literal in
its cell or a true predecessor entry. The final entry must be true. -/
def RowConstraints {n : ℕ} (literal accumulated : Fin n → Bool) : Prop :=
  (∀ i, accumulated i = true →
    literal i = true ∨ ∃ j, j.val + 1 = i.val ∧ accumulated j = true) ∧
  ∀ i, i.val + 1 = n → accumulated i = true

theorem row_forward {n : ℕ} {literal accumulated : Fin n → Bool}
    (h : RowConstraints literal accumulated) (i : Fin n) (hi : accumulated i = true) :
    ∃ j : Fin n, j.val ≤ i.val ∧ literal j = true := by
  induction k : i.val using Nat.strong_induction_on generalizing i with
  | h value ih =>
    rcases h.1 i hi with a | ⟨j, hj, hp⟩
    · exact ⟨i, by omega, a⟩
    · obtain ⟨u, hu, hl⟩ := ih j.val (by omega) j hp rfl
      exact ⟨u, by omega, hl⟩

theorem row_iff {n : ℕ} (hn : 0 < n) (literal : Fin n → Bool) :
    (∃ accumulated, RowConstraints literal accumulated) ↔ ∃ i, literal i = true := by
  classical
  constructor
  · rintro ⟨accumulated, h⟩
    let i : Fin n := ⟨n - 1, by omega⟩
    obtain ⟨j, _, hj⟩ := row_forward h i (h.2 i (by dsimp [i]; omega))
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    refine ⟨fun i => decide (∃ j : Fin n, j.val ≤ i.val ∧ literal j = true), ?_, ?_⟩
    · intro i hi
      obtain ⟨u, hu, hl⟩ := of_decide_eq_true hi
      by_cases e : u = i
      · exact Or.inl (e ▸ hl)
      · have hv : u.val ≠ i.val := fun h => e (Fin.ext h)
        let v : Fin n := ⟨i.val - 1, by omega⟩
        exact Or.inr ⟨v, by dsimp [v]; omega,
          decide_eq_true ⟨u, by dsimp [v]; omega, hl⟩⟩
    · intro i hi
      exact decide_eq_true ⟨j, by have := j.isLt; omega, hj⟩

/-- Equalities between adjacent copies force one assignment per column. -/
theorem column_constant {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → Bool)
    (h : ∀ a b, a.val + 1 = b.val → ∀ j, x a j = x b j)
    (i : Fin m) (j : Fin n) : x ⟨0, hm⟩ j = x i j := by
  induction k : i.val using Nat.strong_induction_on generalizing i with
  | h value ih =>
    by_cases hz : value = 0
    · have e : i = ⟨0, hm⟩ := Fin.ext (by change i.val = 0; omega)
      rw [e]
    · let a : Fin m := ⟨i.val - 1, by omega⟩
      exact (ih a.val (by dsimp [a]; omega) a rfl).trans
        (h a i (by dsimp [a]; omega) j)

/-- Each entry specifies how a column's value contributes to its row's
clause. The function is constant false for an absent literal. -/
theorem grid_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (literal : Fin m → Fin n → Bool → Bool) :
    (∃ x y : Fin m → Fin n → Bool,
      (∀ a b, a.val + 1 = b.val → ∀ j, x a j = x b j) ∧
      ∀ a, RowConstraints (fun j => literal a j (x a j)) (y a)) ↔
    ∃ assignment : Fin n → Bool, ∀ a, ∃ j, literal a j (assignment j) = true := by
  classical
  constructor
  · rintro ⟨x, y, hx, hy⟩
    refine ⟨x ⟨0, hm⟩, fun a => ?_⟩
    obtain ⟨j, hj⟩ := (row_iff hn _).mp ⟨y a, hy a⟩
    exact ⟨j, by rw [column_constant hm x hx a j]; exact hj⟩
  · rintro ⟨assignment, h⟩
    choose y hy using fun a => (row_iff hn _).mpr (h a)
    exact ⟨fun _ => assignment, y, fun _ _ _ _ => rfl, hy⟩

set_option genSizeOfSpec false in
/-- Variables local to one cell. The first is a copy of the input
variable and the second records the disjunction up to that cell. -/
inductive Variable (m n : ℕ)
  | copy (row : Fin m) (col : Fin n)
  | accumulated (row : Fin m) (col : Fin n)
  deriving DecidableEq

abbrev Literal (m n : ℕ) := Variable m n × Bool

/-- The four available clause positions at a cell. An absent clause
is a blank layer. An absent input literal is omitted from the clause. -/
def cellClauses {m n : ℕ} (a : Fin m) (b : Fin n) (sign : Option Bool) :
    Fin 4 → Option (List (Literal m n)) :=
  fun i =>
    if i.val = 0 then
      if h : a.val + 1 < m then
        some [(.copy a b, false), (.copy ⟨a.val + 1, h⟩ b, true)]
      else none
    else if i.val = 1 then
      if h : a.val + 1 < m then
        some [(.copy a b, true), (.copy ⟨a.val + 1, h⟩ b, false)]
      else none
    else if i.val = 2 then
      some ((.accumulated a b, false) ::
        (if h : b.val > 0 then
          [(.accumulated a ⟨b.val - 1, by omega⟩, true)] else []) ++
        (sign.toList.map fun polarity => (.copy a b, polarity)))
    else if b.val + 1 = n then some [(.accumulated a b, true)] else none

def ClauseHolds {m n : ℕ} (assign : Variable m n → Bool)
    (clause : List (Literal m n)) : Prop :=
  ∃ l ∈ clause, assign l.1 = l.2

def Holds {m n : ℕ} (sign : Fin m → Fin n → Option Bool)
    (assign : Variable m n → Bool) : Prop :=
  ∀ a b i clause, cellClauses a b (sign a b) i = some clause → ClauseHolds assign clause

def entry (sign : Option Bool) (value : Bool) : Bool :=
  match sign with
  | none => false
  | some s => value == s

theorem entry_true {sign : Option Bool} {v : Bool} :
    entry sign v = true ↔ sign = some v := by
  cases sign <;> cases v <;> simp [entry]

theorem copy_next {m n : ℕ} {sign : Fin m → Fin n → Option Bool}
    {ρ : Variable m n → Bool} (hr : Holds sign ρ) (a : Fin m) (b : Fin n)
    (h : a.val + 1 < m) :
    ρ (.copy a b) = ρ (.copy ⟨a.val + 1, h⟩ b) := by
  have p := hr a b 0 [(.copy a b, false), (.copy ⟨a.val + 1, h⟩ b, true)] (by simp [cellClauses, h])
  have q := hr a b 1 [(.copy a b, true), (.copy ⟨a.val + 1, h⟩ b, false)] (by simp [cellClauses, h])
  simp [ClauseHolds] at p q
  cases h₁ : ρ (.copy a b) <;> cases h₂ : ρ (.copy ⟨a.val + 1, h⟩ b) <;>
    simp_all

theorem row_of_holds {m n : ℕ} {sign : Fin m → Fin n → Option Bool}
    {ρ : Variable m n → Bool} (hr : Holds sign ρ) (a : Fin m) :
    RowConstraints (fun b => entry (sign a b) (ρ (.copy a b)))
      (fun b => ρ (.accumulated a b)) := by
  constructor
  · intro b ht
    have hh := hr a b 2 _ (by rfl)
    change ClauseHolds ρ ((.accumulated a b, false) ::
      (if h : b.val > 0 then [(.accumulated a ⟨b.val - 1, by omega⟩, true)] else []) ++
      ((sign a b).toList.map fun polarity => (.copy a b, polarity))) at hh
    obtain ⟨⟨v,t⟩, hm, hv⟩ := hh
    simp only [List.mem_cons, List.mem_append] at hm
    change ρ (.accumulated a b) = true at ht
    change ρ v = t at hv
    rcases hm with (he | hm) | hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      simp [ht] at hv
    · split at hm
      · simp only [List.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        exact Or.inr ⟨_, by change b.val - 1 + 1 = b.val; omega, hv⟩
      · simp at hm
    · obtain ⟨s, hs, e⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at e
      rcases e with ⟨rfl, rfl⟩
      cases hsign : sign a b <;> simp_all [entry_true]
  · intro b hb
    have h := hr a b 3 [(.accumulated a b, true)] (by simp [cellClauses, hb])
    simpa [ClauseHolds] using h

theorem holds_of_grid {m n : ℕ} (sign : Fin m → Fin n → Option Bool)
    (x y : Fin m → Fin n → Bool)
    (hx : ∀ a b, a.val + 1 = b.val → ∀ j, x a j = x b j)
    (hy : ∀ a, RowConstraints (fun j => entry (sign a j) (x a j)) (y a)) :
    Holds sign (fun v => match v with
      | .copy a b => x a b
      | .accumulated a b => y a b) := by
  intro a b i clause hc
  unfold cellClauses at hc
  split at hc
  · split at hc
    · rename_i h
      cases hc
      have e := hx a ⟨a.val + 1, h⟩ rfl b
      simp only [ClauseHolds, List.mem_cons, List.not_mem_nil, or_false]
      cases hval : x a b <;> simp_all
    · contradiction
  · split at hc
    · split at hc
      · rename_i h
        cases hc
        have e := hx a ⟨a.val + 1, h⟩ rfl b
        simp only [ClauseHolds, List.mem_cons, List.not_mem_nil, or_false]
        cases hval : x a b <;> simp_all
      · contradiction
    · split at hc
      · cases hc
        by_cases ht : y a b = true
        · rcases (hy a).1 b ht with hit | ⟨j, hj, hjt⟩
          · have hs := entry_true.mp hit
            refine ⟨(.copy a b, x a b), List.mem_append_right _ ?_, rfl⟩
            rw [hs]
            simp
          · have hb : 0 < b.val := by omega
            have he : j = ⟨b.val - 1, by omega⟩ := Fin.ext (by
              change j.val = b.val - 1
              omega)
            refine ⟨(.accumulated a j, true), List.mem_append_left _ ?_, hjt⟩
            simp [hb, he]
        · exact ⟨(.accumulated a b, false), List.mem_append_left _ (by simp),
            Bool.eq_false_iff.mpr ht⟩
      · split at hc
        · rename_i hb
          cases hc
          exact ⟨(.accumulated a b, true), by simp, (hy a).2 b hb⟩
        · contradiction

theorem clauses_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (sign : Fin m → Fin n → Option Bool) :
    (∃ ρ, Holds sign ρ) ↔
    ∃ assign : Fin n → Bool, ∀ a, ∃ b, sign a b = some (assign b) := by
  have g := grid_iff hm hn (fun a b => entry (sign a b))
  simp only [entry_true] at g
  rw [← g]
  constructor
  · rintro ⟨ρ, h⟩
    refine ⟨fun a b => ρ (.copy a b), fun a b => ρ (.accumulated a b), ?_, row_of_holds h⟩
    intro a b e j
    have lt : a.val + 1 < m := e.symm ▸ b.isLt
    have eq : (⟨a.val + 1, lt⟩ : Fin m) = b := Fin.ext e
    simpa only [eq] using copy_next h a j lt
  · rintro ⟨x, y, hx, hy⟩
    exact ⟨_, holds_of_grid sign x y hx hy⟩

end Lax715214Proofs.BandwidthGrid
