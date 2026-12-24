import Lax334601Proofs.CW7.Items
import Mathlib.Data.Finset.Image

/-! Working with induced subsets, different palettes and operands
painted with the required labels. -/
namespace Lax334601Proofs.CW7
set_option autoImplicit false

variable {V U A B L K : Type} {E : Rel V} {P Q : V → Prop} {l : V → L}
  {c : V → A} {d : V → B}

theorem Tree.sub (t : Tree E P l) (h : ∀ x, Q x → P x) : Tree E Q l :=
  t.pull (f := id) Function.injective_id h (fun _ _ _ _ => Iff.rfl)

/-- Only need to inject vertices in the restricted domain. -/
theorem Tree.reindex (t : Tree E P l) {R : U → Prop} {f : U → V} {F : Rel U}
    (inj : ∀ x y, R x → R y → f x = f y → x = y) (sub : ∀ x, R x → P (f x))
    (adj : ∀ x y, R x → R y → (F x y ↔ E (f x) (f y))) :
    Tree F R (l ∘ f) := by
  induction t generalizing R with
  | leaf P l h => exact .leaf R _ fun _ _ x y => inj _ _ x y (h (sub _ x) (sub _ y))
  | map t l' h ih =>
      exact .map (ih inj sub adj) _ fun _ _ x y eq => h (sub _ x) (sub _ y) eq
  | fork P l s h t ih =>
      refine .fork _ _ (s ∘ f) ?_ ?_
      · intro x y hx hy e ne
        obtain ⟨hl,k⟩ := h (sub _ hx) (sub _ hy) ((adj _ _ hx hy).mp e) ne
        exact ⟨hl, fun _ _ hu hv ex ey =>
          (adj _ _ hu hv).mpr (k (sub _ hu) (sub _ hv) ex ey)⟩
      · intro i
        exact ih i (fun x y hx hy => inj x y hx.1 hy.1) (fun x hx => ⟨sub _ hx.1,hx.2⟩)
          (fun x y hx hy => adj x y hx.1 hy.1)

theorem Possible.recolor (t : Possible L E P c) {w : V → L}
    (h : Refines P c w) : Tree E P w := by
  obtain ⟨_,u,r⟩ := t
  exact u.map _ (r.trans h)

theorem Possible.push (t : Possible L E P c) [Nonempty L] {R : U → Prop} {F : Rel U}
    {d : U → B} (f : V → U) (covers : ∀ x, R x → ∃ v, P v ∧ f v = x)
    (adj : ∀ x y, P x → P y → (E x y ↔ F (f x) (f y)))
    (out : Refines P c (d ∘ f)) : Possible L F R d := by
  classical
  by_cases empty : ∀ x, ¬ R x
  · exact ⟨fun _ => Classical.arbitrary L,.leaf _ _ (fun _ _ x => (empty _ x).elim),
      fun _ _ x => (empty _ x).elim⟩
  push Not at empty
  obtain ⟨u,hu⟩ := empty
  obtain ⟨v,hv,_⟩ := covers _ hu
  have g : ∀ x, ∃ y, P y ∧ (R x → f y = x) := by
    intro x
    by_cases h : R x
    · obtain ⟨y,hy,e⟩ := covers x h
      exact ⟨y,hy,fun _ => e⟩
    · exact ⟨v,hv,fun e => (h e).elim⟩
  choose r hr er using g
  obtain ⟨_,t,h⟩ := t
  have emb : ∀ x y, R x → R y → r x = r y → x = y :=
    fun x y a b e => (er _ a).symm.trans ((congrArg f e).trans (er _ b))
  have ok : ∀ x y, R x → R y → (F x y ↔ E (r x) (r y)) := by
    intro x y a b
    rw [adj _ _ (hr _) (hr _),er _ a,er _ b]
  refine ⟨_,t.reindex (f := r) emb (fun x _ => hr x) ok,?_⟩
  intro x y a b e
  have k : d (f (r x)) = d (f (r y)) := out (hr _) (hr _) (h (hr _) (hr _) e)
  rwa [er _ a,er _ b] at k

/-- All vertices may first be created on distinct labels. -/
theorem distinct [Fintype L] {f : V → L}
    (h : ∀ x y, P x → P y → f x = f y → x = y) : Possible L E P c := by
  classical
  have go (s : Finset L) : Tree E (fun x => P x ∧ f x ∈ s) f := by
    induction s using Finset.induction_on with
    | empty => exact .leaf _ _ (by simp)
    | @insert a s _ ih =>
      refine .fork _ _ (fun v => decide (f v = a)) ?_ ?_
      · intro x y hx hy e ne
        refine ⟨fun eq => ne (by simp only [eq]),?_⟩
        intro u v hu hv ex ey
        rwa [h _ _ hu.1 hx.1 ex,h _ _ hv.1 hy.1 ey]
      · rintro (_|_)
        · apply ih.sub
          rintro x ⟨⟨hx,k⟩,e⟩
          simp at e
          exact ⟨hx,(Finset.mem_insert.mp k).resolve_left e⟩
        · apply Tree.leaf
          rintro x y ⟨⟨hx,_⟩,e⟩ ⟨⟨hy,_⟩,g⟩
          exact h x y hx hy ((of_decide_eq_true e).trans (of_decide_eq_true g).symm)
  exact ⟨f,(go Finset.univ).sub (fun _ x => ⟨x,Finset.mem_univ _⟩),
    fun _ _ x y eq => congrArg c (h _ _ x y eq)⟩

end Lax334601Proofs.CW7
