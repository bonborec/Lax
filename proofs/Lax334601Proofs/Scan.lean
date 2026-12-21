import Lax334601Proofs.Indexed

namespace Lax334601Proofs.Machine
variable {α β γ V U : Type} {X : Context α} {Y : Context β} {Z : Context γ}
  {l m : α → List V} {π : β → α}

/-- Information available about the element at a loop iteration. -/
abbrev View (V : Type) := ∀ {α : Type}, Context α → (α → V) → Prop

def Fixed : View V := fun {_} _ v => ∃ x, ∀ b, v b = x
def Numeric : View ℕ := fun {_} X v => Calc X v

/-- An indexed traversal supports any polynomial-time body. It can both
return a sum and write a concatenation. Values of an arbitrary inductive
type need never be stored as RAM words. -/
def Scan (X : Context α) (l : α → List V) (P : View V) :=
  ∀ ⦃β : Type⦄ ⦃Y : Context β⦄ ⦃π : β → α⦄, Extends Y X π →
    ∀ (f : β → V → ℕ → ℕ) (u : β → V → ℕ → List ℕ),
      (∀ {γ : Type} {Z : Context γ} {σ : γ → β}, Extends Z Y σ →
        ∀ {v : γ → V} {i : γ → ℕ}, P Z v → Calc Z i →
          (∀ c, v c ∈ l (π (σ c))) →
          Does Z (fun c => f (σ c) (v c) (i c)) (fun c => u (σ c) (v c) (i c))) →
      Does Y (fun b => tally (l (π b)) (f b)) (fun b => stream (l (π b)) (u b))

variable {P : View V} {Q : View U}

theorem Does.congr {f g : α → ℕ} {u v : α → List ℕ} (h : Does X f u)
    (e : ∀ a, f a = g a) (d : ∀ a, u a = v a) : Does X g v := by
  rwa [← funext e,← funext d]

theorem Scan.lift (h : Scan X l P) (e : Extends Y X π) : Scan Y (fun b => l (π b)) P :=
  fun _ _ _ d => h (e.trans d)

theorem Scan.congr (h : Scan X l P) (eq : ∀ a, l a = m a) : Scan X m P := funext eq ▸ h

theorem Scan.sum (h : Scan X l P) (f : α → V → ℕ → ℕ)
    (body : ∀ {β : Type} {Y : Context β} {π : β → α}, Extends Y X π →
        ∀ {v : β → V} {i : β → ℕ}, P Y v → Calc Y i → (∀ b, v b ∈ l (π b)) →
          Calc Y (fun b => f (π b) (v b) (i b))) :
    Calc X (fun a => tally (l a) (f a)) := by
  have hh := h (Extends.refl X) f (fun _ _ _ => [])
    (fun e _ _ hv hi hm => body e hv hi hm)
  simpa only [id_eq,stream_const_nil,Calc] using hh

theorem Scan.print (h : Scan X l P) (u : α → V → ℕ → List ℕ)
    (body : ∀ {β : Type} {Y : Context β} {π : β → α}, Extends Y X π →
        ∀ {v : β → V} {i : β → ℕ}, P Y v → Calc Y i → (∀ b, v b ∈ l (π b)) →
          Print Y (fun b => u (π b) (v b) (i b))) :
    Print X (fun a => stream (l a) (u a)) := by
  have hh := h (Extends.refl X) (fun _ _ _ => 0) u
    (fun e _ _ hv hi hm => (body e hv hi hm).erase)
  exact ⟨_,hh⟩

theorem Scan.length (h : Scan X l P) : Calc X (fun a => (l a).length) :=
  (h.sum (fun _ _ _ => 1) (fun _ _ _ _ _ _ => Calc.const _ 1)).congr (fun _ => tally_length _)

theorem Scan.empty (X : Context α) (P : View V) : Scan X (fun _ => []) P := by
  intro β Y π e f u body
  exact Calc.const Y 0

theorem Scan.one {v : α → V}
    (hv : ∀ {β : Type} {Y : Context β} {π : β → α}, Extends Y X π → P Y (fun b => v (π b))) :
    Scan X (fun a => [v a]) P := by
  intro β Y π e f u body
  have h := body (Extends.refl Y) (hv e) (Calc.const Y 0) (by simp)
  exact h.congr (by simp [tally]) (by simp [stream])

theorem Scan.range {f : α → ℕ} (hf : Calc X f) :
    Scan X (fun a => List.range (f a)) Numeric := by
  intro β Y π e g u body
  have hn := hf.lift e
  have h := Does.loop (G := fun b i => g b i i) (U := fun b i => u b i i) hn
    (fun r hr => body (loopExtends Y _ r hr) (loopIndex hn hr) (loopIndex hn hr)
      (fun z => List.mem_range.mpr z.2.isLt))
  exact h.congr (fun _ => (tally_range _ _).symm) (fun _ => (stream_range _ _).symm)

theorem Scan.append (h : Scan X l P) (k : Scan X m P) :
    Scan X (fun a => l a ++ m a) P := by
  intro β Y π e f u body
  have left := h e f u (fun d _ _ hv hi hm => body d hv hi (fun b => List.mem_append_left _ (hm b)))
  have right := k e (fun b v i => f b v ((l (π b)).length + i))
    (fun b v i => u b v ((l (π b)).length + i))
    (fun d _ _ hv hi hm => body d hv (((h.length.lift e).lift d).add hi)
      (fun b => List.mem_append_right _ (hm b)))
  exact (left.bin right .plus).congr (fun _ => (tally_append _ _ _).symm)
    (fun _ => (stream_append _ _ _).symm)

theorem Scan.const (X : Context α) (xs : List V) : Scan X (fun _ => xs) Fixed := by
  induction xs with
  | nil => exact empty _ _
  | cons x xs ih =>
    have head : Scan X (fun _ => [x]) Fixed := one (X := X) (P := Fixed) (v := fun _ => x) (fun _ => ⟨x,fun _ => rfl⟩)
    exact head.append ih

theorem Scan.map (h : Scan X l P) (f : α → V → U)
    (value : ∀ {β : Type} {Y : Context β} {π : β → α}, Extends Y X π →
      ∀ {v : β → V}, P Y v → (∀ b, v b ∈ l (π b)) → Q Y (fun b => f (π b) (v b))) :
    Scan X (fun a => (l a).map (f a)) Q := by
  intro β Y π e g u body
  have hh := h e (fun b v i => g b (f (π b) v) i) (fun b v i => u b (f (π b) v) i)
    (fun d _ _ hv hi hm => body d (value (e.trans d) hv hm) hi
      (fun c => List.mem_map.mpr ⟨_,hm c,rfl⟩))
  exact hh.congr (fun _ => (tally_map _ _ _).symm) (fun _ => (stream_map _ _ _).symm)

theorem Scan.prefix (h : Scan X l P) (f : α → V → List U) {i : α → ℕ} (hi : Calc X i)
    (part : ∀ {β : Type} {Y : Context β} {π : β → α}, Extends Y X π →
      ∀ {v : β → V}, P Y v → (∀ b, v b ∈ l (π b)) → Scan Y (fun b => f (π b) (v b)) Q) :
    Calc X (fun a => start (l a) (f a) (i a)) := by
  refine (h.sum (fun a v j => if j < i a then (f a v).length else 0) ?_).congr
    (fun _ => (start_tally _ _ _).symm)
  intro β Y π e v j hv hj hm
  exact (hj.lt (hi.lift e)).ite (part e hv hm).length (Calc.const Y 0)

theorem Scan.flat (h : Scan X l P) (f : α → V → List U)
    (part : ∀ {β : Type} {Y : Context β} {π : β → α}, Extends Y X π →
      ∀ {v : β → V}, P Y v → (∀ b, v b ∈ l (π b)) → Scan Y (fun b => f (π b) (v b)) Q) :
    Scan X (fun a => (l a).flatMap (f a)) Q := by
  intro β Y π e g u body
  have hh : Does Y
      (fun b => tally (l (π b)) (fun v i =>
        tally (f (π b) v) (fun w j => g b w (start (l (π b)) (f (π b)) i + j))))
      (fun b => stream (l (π b)) (fun v i =>
        stream (f (π b) v) (fun w j => u b w (start (l (π b)) (f (π b)) i + j)))) := by
    apply h e
    intro γ Z σ d v i hv hi hm
    have ds := e.trans d
    have hs := (h.lift ds).prefix (Q := Q) (fun c => f (π (σ c))) hi
      (fun e' _ hv' hm' => part (ds.trans e') hv' hm')
    apply part ds hv hm (Extends.refl Z)
    intro δ D τ e' w j hw hj hm'
    exact body (d.trans e') hw ((hs.lift e').add hj)
      (fun c => List.mem_flatMap.mpr ⟨_,hm (τ c),hm' c⟩)
  exact hh.congr (fun _ => (tally_flat _ _ _).symm) (fun _ => (stream_flat _ _ _).symm)

variable {p : α → Prop} {f : α → ℕ} {u : α → List ℕ}

theorem Does.mask [DecidablePred p] (h : Test X p)
    (k : Does (X.restrict p) (fun a => f a.val) (fun a => u a.val)) :
    Does X (fun a => if p a then f a else 0) (fun a => if p a then u a else []) := by
  have hh : Calc X (fun a => flag (p a)) := h
  refine (Does.loop (G := fun a _ => f a) (U := fun a _ => u a) hh ?_).congr ?_ ?_
  · intro r hr
    have e := loopExtends X r hr (F := fun a => flag (p a))
    have hp (z : Iter (fun a => flag (p a))) : p z.1 := by
      by_contra hn
      simpa [hn] using z.2.isLt
    exact k.lift (e.subtype hp)
  · intro a
    by_cases hp : p a <;> simp [hp,total]
  · intro a
    by_cases hp : p a <;> simp [hp,prints]

theorem Does.split (h : Test X p)
    (yes : Does (X.restrict p) (fun a => f a.val) (fun a => u a.val))
    (no : Does (X.restrict (fun a => ¬p a)) (fun a => f a.val) (fun a => u a.val)) :
    Does X f u := by
  classical
  refine ((Does.mask (f := f) (u := u) h yes).bin
    (Does.mask (f := f) (u := u) h.not no) .plus).congr ?_ ?_
  all_goals intro a; by_cases hp : p a <;> simp [hp,Op.fn]

theorem Scan.split (h : Test X p)
    (yes : Scan (X.restrict p) (fun a => l a.val) P)
    (no : Scan (X.restrict (fun a => ¬p a)) (fun a => l a.val) P) : Scan X l P := by
  intro β Y π e g out body
  apply Does.split (h.lift e)
  · have d := on_subset Y (fun b => p (π b))
    have d' := (e.trans d).subtype (P := p) (fun b => b.property)
    exact yes d' (fun b => g b.val) (fun b => out b.val)
      (fun a _ _ hv hi hm => body (d.trans a) hv hi hm)
  · have d := on_subset Y (fun b => ¬p (π b))
    have d' := (e.trans d).subtype (P := fun a => ¬p a) (fun b => b.property)
    exact no d' (fun b => g b.val) (fun b => out b.val)
      (fun a _ _ hv hi hm => body (d.trans a) hv hi hm)

theorem Scan.ite [DecidablePred p] (h : Test X p) (yes : Scan X l P) (no : Scan X m P) :
    Scan X (fun a => if p a then l a else m a) P := by
  apply Scan.split h
  · exact (yes.lift (on_subset X p)).congr (fun a => (if_pos a.property).symm)
  · exact (no.lift (on_subset X (fun a => ¬p a))).congr (fun a => (if_neg a.property).symm)

end Lax334601Proofs.Machine
