import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
Seven labels with prescribed outputs.  A tree records the label map immediately
after each union; every crossing edge must be supported by a complete pair.
A leaf is permitted to be empty, to simplify restriction.  No distinction is
made between cutting a join before and after the union that first requires it.
-/

namespace Lax334601Proofs.CW7

set_option autoImplicit false
abbrev Label := Fin 7
abbrev Rel (V : Type) := V → V → Prop
variable {V U A B : Type} {L : Type} {E : Rel V} {P : V → Prop} {l : V → L}
  {c : V → A} {d : V → B}

/-- Every equality for c in P is an equality for d. -/
def Refines (P : V → Prop) (c : V → A) (d : V → B) : Prop :=
  ∀ ⦃x y⦄, P x → P y → c x = c y → d x = d y

theorem Refines.trans {w : V → L} (h : Refines P w c) (k : Refines P c d) :
    Refines P w d :=
  fun _ _ x y e => k x y (h x y e)

/-- Crossing edges require complete joins on distinct labels. -/
def Cross (E : Rel V) (P : V → Prop) (l : V → L) (s : V → Bool) : Prop :=
  ∀ ⦃x y⦄, P x → P y → E x y → s x ≠ s y →
    l x ≠ l y ∧ ∀ ⦃u v⦄, P u → P v → l u = l x → l v = l y → E u v

inductive Tree (E : Rel V) : (V → Prop) → (V → L) → Prop where
  | leaf (P : V → Prop) (l : V → L) (h : ∀ ⦃x y⦄, P x → P y → x = y) : Tree E P l
  | map {P : V → Prop} {l : V → L} (t : Tree E P l) (l' : V → L) (h : Refines P l l') : Tree E P l'
  | fork (P : V → Prop) (l : V → L) (s : V → Bool) (h : Cross E P l s)
      (t : ∀ i : Bool, Tree E (fun x => P x ∧ s x = i) l) : Tree E P l

/-- Existence of a partition tree with the indicated alphabet and outputs. -/
def Possible (L : Type) (E : Rel V) (P : V → Prop) (c : V → A) : Prop :=
  ∃ l : V → L, Tree E P l ∧ Refines P l c

abbrev Good (E : Rel V) (P : V → Prop) (c : V → A) := Possible Label E P c

theorem Tree.pull (t : Tree E P l) {Q : U → Prop} {f : U → V} {F : Rel U}
    (inj : Function.Injective f) (sub : ∀ x, Q x → P (f x))
    (adj : ∀ x y, Q x → Q y → (F x y ↔ E (f x) (f y))) :
    Tree F Q (l ∘ f) := by
  induction t generalizing Q with
  | leaf P l h => exact .leaf Q _ fun _ _ hx hy => inj (h (sub _ hx) (sub _ hy))
  | map t l' h ih =>
      exact .map (ih sub adj) _ fun _ _ x y eq => h (sub _ x) (sub _ y) eq
  | fork P l s h t ih =>
      refine .fork _ _ (s ∘ f) ?_ ?_
      · intro x y hx hy e ne
        obtain ⟨hl,k⟩ := h (sub _ hx) (sub _ hy) ((adj _ _ hx hy).mp e) ne
        exact ⟨hl, fun _ _ hu hv ex ey =>
          (adj _ _ hu hv).mpr (k (sub _ hu) (sub _ hv) ex ey)⟩
      · intro i
        exact ih i (fun x hx => ⟨sub _ hx.1,hx.2⟩)
          (fun x y hx hy => adj x y hx.1 hy.1)

theorem Good.pull (t : Good E P c) {Q : U → Prop} {f : U → V} {F : Rel U}
    {a : U → B} (inj : Function.Injective f) (sub : ∀ x, Q x → P (f x))
    (adj : ∀ x y, Q x → Q y → (F x y ↔ E (f x) (f y)))
    (out : Refines Q (c ∘ f) a) : Good F Q a := by
  obtain ⟨l,h,r⟩ := t
  exact ⟨_,h.pull inj sub adj, fun _ _ hx hy eq =>
    out hx hy (r (sub _ hx) (sub _ hy) eq)⟩

/-- The partition at a last nontrivial union. -/
structure Cut (E : Rel V) (P : V → Prop) (c : V → A) where
  lab : V → Label
  side : V → Bool
  tree : Tree E P lab
  ref : Refines P lab c
  cross : Cross E P lab side
  both : ∀ i, ∃ x, P x ∧ side x = i

theorem Tree.last {l : V → Label} (t : Tree E P l) (r : Refines P l c)
    (many : ∃ x y, P x ∧ P y ∧ x ≠ y) : Nonempty (Cut E P c) := by
  classical
  induction t with
  | leaf P l h =>
      obtain ⟨x,y,hx,hy,ne⟩ := many
      exact False.elim (ne (h hx hy))
  | map _ _ h ih => exact ih (h.trans r) many
  | fork P l s h t ih =>
      by_cases a : ∀ i, ∃ x, P x ∧ s x = i
      · exact ⟨⟨l,s,.fork _ _ _ h t,r,h,a⟩⟩
      push Not at a
      obtain ⟨i,hi⟩ := a
      have eq : (fun x => P x ∧ s x = !i) = P := by
        funext x
        apply propext
        exact ⟨And.left,fun hx => ⟨hx,by have := hi x hx; cases i <;> cases b : s x <;> grind⟩⟩
      have e := ih (!i)
      rw [eq] at e
      exact e r many

theorem Good.last (g : Good E P c) (many : ∃ x y, P x ∧ P y ∧ x ≠ y) :
    Nonempty (Cut E P c) := by
  obtain ⟨_,t,h⟩ := g
  exact t.last h many

/-- Six possible final classes. -/
abbrev Color := Fin 6

variable {m : V → Color}

def Live (P : V → Prop) (m : V → Color) : Prop :=
  ∀ j, ∃ x, P x ∧ m x = j

theorem Live.many (a : Live P m) : ∃ x y, P x ∧ P y ∧ x ≠ y := by
  obtain ⟨x,hx,e⟩ := a 0
  obtain ⟨y,hy,f⟩ := a 1
  exact ⟨x,y,hx,hy,fun h => by subst y; exact (by decide : (0 : Color) ≠ 1) (e.symm.trans f)⟩

namespace Cut

variable (q : Cut E P m)

def Intact (i : Color) : Prop :=
  ∀ ⦃x y⦄, P x → P y → m x = i → m y = i → q.lab x = q.lab y

theorem flat_false {i : Bool} (k : ∀ x, P x → q.side x = i) : False := by
  obtain ⟨x,hx,e⟩ := q.both (!i)
  rw [k x hx] at e
  cases i <;> contradiction

theorem stay {x y u v : V} (hx : P x) (hy : P y) (hu : P u) (hv : P v)
    (e : E x y) (miss : ¬ E u v) (ex : q.lab u = q.lab x)
    (ey : q.lab v = q.lab y) : q.side x = q.side y := by
  by_contra h
  exact miss ((q.cross hx hy e h).2 hu hv ex ey)

theorem stayL {x y u : V} (hx : P x) (hy : P y) (hu : P u)
    (e : E x y) (miss : ¬ E u y) (ex : q.lab u = q.lab x) :
    q.side x = q.side y := q.stay hx hy hu hy e miss ex rfl

theorem stayR {x y v : V} (hx : P x) (hy : P y) (hv : P v)
    (e : E x y) (miss : ¬ E x v) (ey : q.lab v = q.lab y) :
    q.side x = q.side y := q.stay hx hy hx hv e miss rfl ey

/-- If one class splits, forbid any other extra label beyond the two in that class. -/
theorem full (a : Live P m) {i : Color} {x y : V}
    (hx : P x) (hy : P y) (mx : m x = i) (my : m y = i) (ne : q.lab x ≠ q.lab y) :
    (∀ j, j ≠ i → q.Intact j) ∧
    ∀ z, P z → m z = i → q.lab z = q.lab x ∨ q.lab z = q.lab y := by
  classical
  choose v hv ev using a
  let r (j : Color) := if j = i then x else v j
  have hr (j) : P (r j) := by unfold r; split <;> [exact hx; exact hv j]
  have er (j) : m (r j) = j := by unfold r; split <;> grind
  let f (z : Option Color) := match z with
    | none => q.lab y
    | some j => q.lab (r j)
  have no (j) (e : q.lab y = q.lab (r j)) : False := by
    have e' := q.ref hy (hr j) e
    rw [my,er] at e'
    subst j
    simp [r] at e
    exact ne e.symm
  have inj : Function.Injective f := by
    rintro (_|j) (_|k) e
    · rfl
    · exact (no k e).elim
    · exact (no j e.symm).elim
    · have h := q.ref (hr j) (hr k) e
      rw [er,er] at h
      rw [h]
  have sur : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp [Color,Label]⟩ |>.2
  have cover (z) (hz : P z) : q.lab z = q.lab (r (m z)) ∨
      (m z = i ∧ q.lab z = q.lab y) := by
    obtain ⟨_|j,eq⟩ := sur (q.lab z)
    · exact .inr ⟨(q.ref hz hy eq.symm).trans my,eq.symm⟩
    · change q.lab (r j) = q.lab z at eq
      have h := q.ref (hr j) hz eq
      rw [er] at h
      rw [← h]
      exact .inl eq.symm
  constructor
  · intro j hj u v' hu hv' eu ev'
    have i1 := cover u hu
    have i2 := cover v' hv'
    rw [eu] at i1
    rw [ev'] at i2
    exact (i1.resolve_right (fun k => hj k.1)).trans
      (i2.resolve_right (fun k => hj k.1)).symm
  · intro z hz mz
    have h := cover z hz
    simp [mz,r] at h
    exact h

theorem either (a : Live P m) {i j : Color} (ne : i ≠ j) :
    q.Intact i ∨ q.Intact j := by
  by_cases h : q.Intact i
  · exact .inl h
  unfold Intact at h
  push Not at h
  obtain ⟨x,y,hx,hy,mx,my,hl⟩ := h
  exact .inr ((q.full a hx hy mx my hl).1 j ne.symm)

end Cut
end Lax334601Proofs.CW7
