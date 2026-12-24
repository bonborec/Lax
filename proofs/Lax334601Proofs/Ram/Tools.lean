import Lax334601Proofs.Ram.Scan
import Lax334601Proofs.Ram.Input
import Lax334601Proofs.Ram.Rows

/-!
Further combinators: tests by cases, entries of a scanned list, and the encoding of a graph
given by a scanned list of names and a testable adjacency.
-/

namespace Lax334601Proofs.Machine

set_option autoImplicit false

variable {α β γ V : Type} {X : Context α} {Y : Context β} {Z : Context γ} {π : β → α}

theorem Test.branch {p q r : α → Prop} [DecidablePred p]
    (hp : Test X p) (hq : Test X q) (hr : Test X r) :
    Test X (fun b => if p b then q b else r b) := by
  refine ((hp.and hq).or (hp.not.and hr)).congr ?_
  intro b
  by_cases hb : p b <;> simp [hb]

theorem Test.imp {p q : α → Prop} (hp : Test X p) (hq : Test X q) :
    Test X (fun b => p b → q b) :=
  (hp.not.or hq).congr fun _ => by tauto

/-- A property of a value with finitely many possibilities, each testable. -/
theorem Test.exists_mem {U : Type} (l : List U) (c : α → U) (P : α → U → Prop)
    (hc : ∀ k ∈ l, Test X (fun b => c b = k)) (hP : ∀ k ∈ l, Test X (fun b => P b k)) :
    Test X (fun b => ∃ k ∈ l, c b = k ∧ P b k) := by
  induction l with
  | nil => exact (Test.const X False).congr (by simp)
  | cons k l ih =>
    have h := ((hc k (by simp)).and (hP k (by simp))).or
      (ih (fun k' hk => hc k' (by simp [hk])) (fun k' hk => hP k' (by simp [hk])))
    refine h.congr fun b => ?_
    simp only [List.mem_cons, exists_eq_or_imp]

theorem Test.cases {U : Type} (l : List U) (c : α → U) (P : α → U → Prop)
    (mem : ∀ b, c b ∈ l)
    (hc : ∀ k ∈ l, Test X (fun b => c b = k)) (hP : ∀ k ∈ l, Test X (fun b => P b k)) :
    Test X (fun b => P b (c b)) :=
  (Test.exists_mem l c P hc hP).congr fun b =>
    ⟨fun ⟨_, _, e, h⟩ => e ▸ h, fun h => ⟨_, mem b, rfl, h⟩⟩

theorem Test.bool {a b : α → ℕ} (ha : Calc X a) (hb : Calc X b) (f : Bool → Prop) :
    Test X (fun x => f (decide (a x ≤ b x))) := by
  classical
  refine (Test.branch (ha.le hb) (Test.const X (f true)) (Test.const X (f false))).congr ?_
  intro x
  by_cases h : a x ≤ b x <;> simp [h]

/-! ## Entries of a list -/

theorem tally_pick {l : List V} (g : V → ℕ) (d : V) :
    ∀ j, j < l.length → tally l (fun v i => if i = j then g v else 0) = g (l.getD j d) := by
  induction l with
  | nil => intro j h; simp at h
  | cons x l ih =>
    intro j hj
    rw [tally_cons]
    rcases j with _ | j
    · simp [tally_const_zero]
    · simp only [Nat.add_right_cancel_iff, Nat.zero_ne_add_one, if_false, Nat.zero_add,
        List.getD_cons_succ]
      exact ih j (by simpa using hj)

/-- A numerical component of the entry at a computed position. -/
theorem Scan.pick {l : α → List V} {P : View V} (h : Scan X l P) (g : V → ℕ) (d : V)
    {j : α → ℕ} (hj : Calc X j) (lt : ∀ a, j a < (l a).length)
    (hg : ∀ {β : Type} {Y : Context β} {π : β → α}, Extends Y X π → ∀ {v : β → V}, P Y v →
      Calc Y (fun b => g (v b))) :
    Calc X (fun a => g ((l a).getD (j a) d)) := by
  refine (h.sum (fun a v i => if i = j a then g v else 0) ?_).congr
    (fun a => tally_pick g d (j a) (lt a))
  intro β Y π e v i hv hi _
  have := (hi.eq (hj.lift e)).ite (hg e hv) (Calc.const Y 0)
  exact this

/-! ## Graphs given by names -/

open CSR

/-- A scanned list of names whose adjacency can be tested in every extension. -/
structure Graphs (X : Context α) (P : View V) (l : α → List V) (E : α → V → V → Prop) : Prop where
  scan : Scan X l P
  lift : ∀ {β γ : Type} {Y : Context β} {Z : Context γ} {σ : γ → β}, Extends Z Y σ →
    ∀ {v : β → V}, P Y v → P Z (fun c => v (σ c))
  rel : ∀ {β : Type} {Y : Context β} {π : β → α}, Extends Y X π →
    ∀ {v w : β → V}, P Y v → P Y w → Test Y (fun b => E (π b) (v b) (w b))

variable {P : View V} {l : α → List V} {E : α → V → V → Prop}

theorem Graphs.ext (G : Graphs X P l E) (e : Extends Y X π) :
    Graphs Y P (fun b => l (π b)) (fun b => E (π b)) where
  scan := G.scan.lift e
  lift := G.lift
  rel e' _ _ hv hw := G.rel (e.trans e') hv hw

theorem Graphs.rowLength (G : Graphs X P l E) {v : α → V} (hv : P X v) :
    Calc X (fun b => (row (l b) (E b) (v b)).length) := by
  refine (G.scan.sum (fun b y _ => flag (E b (v b) y)) ?_).congr (fun _ => (row_length _ _ _).symm)
  intro β Y π e w i hw _ _
  exact G.rel e (G.lift e hv) hw

theorem Graphs.cut (G : Graphs X P l E) {f : α → ℕ} (hi : Calc X f) :
    Calc X (fun b => CSR.cut (l b) (E b) (f b)) := by
  refine (G.scan.sum (fun b y j => if j < f b then (row (l b) (E b) y).length else 0) ?_).congr
    (fun _ => (start_tally _ _ _).symm)
  intro β Y π e w j hw hj _
  exact (hj.lt (hi.lift e)).ite ((G.ext e).rowLength hw) (Calc.const Y 0)

theorem Calc.emitUnary {f : α → ℕ} (h : Calc X f) : Print X (fun b => Machine.encode [f b]) := by
  have t := Print.loop h (fun _ _ => [1]) (fun _ _ _ _ => (Calc.const _ 1).emit)
  apply (t.append (Calc.const X 0).emit).congr
  intro b
  have aux (n : ℕ) : prints (fun _ => [1]) n = List.replicate n 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold prints at *
      rw [List.range_succ, List.flatMap_append, ih]
      simp [List.replicate_succ']
  simp [aux, Machine.encode]

theorem print_entry {p : α → Prop} {f : α → ℕ} (hp : Test X p) (hi : Calc X f) :
    Print X (fun b => Machine.encode (entry (p b) (f b))) := by
  classical
  apply (Print.mask (u := fun b => Machine.encode [f b]) hp
    ((hi.lift (on_subset X p)).emitUnary)).congr
  intro b
  by_cases h : p b <;> simp [h, entry, Machine.encode]

theorem Graphs.row (G : Graphs X P l E) {v : α → V} (hv : P X v) :
    Print X (fun b => Machine.encode (CSR.row (l b) (E b) (v b))) := by
  refine (G.scan.print (fun b y j => Machine.encode (entry (E b (v b) y) j)) ?_).congr ?_
  · intro β Y π e w j hw hj _
    exact print_entry (G.rel e (G.lift e hv) hw) hj
  · intro b
    simp [Machine.encode, CSR.row, stream, List.flatMap_assoc]

theorem stream_ignore {U : Type} (l : List U) (f : U → List ℕ) :
    stream l (fun v _ => f v) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [stream_cons, ih]

theorem Graphs.targets (G : Graphs X P l E) :
    Print X (fun b => Machine.encode (CSR.targets (l b) (E b))) := by
  refine (G.scan.print (fun b v _ => Machine.encode (CSR.row (l b) (E b) v)) ?_).congr ?_
  · intro β Y π e w j hw _ _
    exact (G.ext e).row hw
  · intro b
    rw [stream_ignore]
    simp [Machine.encode, CSR.targets, List.flatMap_assoc]

theorem Graphs.offsets (G : Graphs X P l E) :
    Print X (fun b => Machine.encode (CSR.offsets (l b) (E b))) := by
  have n := G.scan.length.add (Calc.const X 1)
  refine (Print.loop n (fun b i => Machine.encode [CSR.cut (l b) (E b) i]) ?_).congr ?_
  · intro β Y π e i hi _
    exact ((G.ext e).cut hi).emitUnary
  · intro b
    simp [prints, Machine.encode, CSR.offsets, List.flatMap_map]

/-- The encoding of the graph can be written. -/
theorem Graphs.write (G : Graphs X P l E) :
    Print X (fun b => Machine.encode (CSR.encode (l b) (E b))) := by
  have n := G.scan.length
  have m := (G.cut n).div (Calc.const X 2)
  apply ((n.emitUnary.append m.emitUnary).append (G.offsets.append G.targets)).congr
  intro b
  simp [Machine.encode, CSR.encode]

end Lax334601Proofs.Machine
