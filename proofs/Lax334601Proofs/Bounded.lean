import Lax334601Proofs.Loop

namespace Lax334601Proofs.Machine
open Lax808846.Ram Lax808846.RamComputes
open Budget
variable {α β γ : Type} {X : Context α} {Y : Context β} {Z : Context γ}
  {f g : α → ℕ} {u v : α → List ℕ} {r j : ℕ}
variable {π : β → α} {P Q : α → Prop}

theorem Print.lift (h : Print X u) (e : Extends Y X π) :
    Print Y (fun b => u (π b)) := by
  obtain ⟨f,h⟩ := h
  exact ⟨_,h.lift e⟩

theorem Print.erase (h : Print X u) : Does X (fun _ => 0) u := by
  obtain ⟨f,h⟩ := h
  have hc : Does X (fun _ => 0) (fun _ => []) := Calc.const X 0
  simpa [Op.fn] using h.bin hc .times

theorem Calc.sum (hf : Calc X f) (g : α → ℕ → ℕ)
    (body : ∀ {β : Type} {Y : Context β} {π : β → α}, Extends Y X π →
      ∀ {i : β → ℕ}, Calc Y i → (∀ b, i b < f (π b)) → Calc Y (fun b => g (π b) (i b))) :
    Calc X (fun a => total (g a) (f a)) := by
  have h := Does.loop (G := g) (U := fun _ _ => []) hf
    (fun r hr => body (loopExtends X f r hr) (loopIndex hf hr) (fun z => z.2.isLt))
  have he : (fun a => prints (fun _ => []) (f a)) = (fun _ => []) := by
    funext a
    simp [prints,List.flatMap_eq_nil_iff]
  rwa [he] at h

theorem Print.loop (hf : Calc X f) (out : α → ℕ → List ℕ)
    (body : ∀ {β : Type} {Y : Context β} {π : β → α}, Extends Y X π →
      ∀ {i : β → ℕ}, Calc Y i → (∀ b, i b < f (π b)) → Print Y (fun b => out (π b) (i b))) :
    Print X (fun a => prints (out a) (f a)) := by
  exact ⟨_,Does.loop (G := fun _ _ => 0) (U := out) hf
    (fun r hr => (body (loopExtends X f r hr) (loopIndex hf hr) (fun z => z.2.isLt)).erase)⟩

open scoped Classical in
noncomputable def flag (p : Prop) : ℕ := if p then 1 else 0
@[simp] theorem flag_yes {p} (h : p) : flag p = 1 := if_pos h
@[simp] theorem flag_no {p} (h : ¬p) : flag p = 0 := if_neg h

def Test (X : Context α) (P : α → Prop) := Calc X (fun a => flag (P a))

theorem Test.lift (h : Test X P) (e : Extends Y X π) : Test Y (fun b => P (π b)) :=
  Calc.lift (f := fun a => flag (P a)) h e

theorem Test.congr (h : Test X P) (e : ∀ a, P a ↔ Q a) : Test X Q :=
  (funext fun a => propext (e a)) ▸ h

theorem Test.const (X : Context α) (p : Prop) : Test X (fun _ => p) :=
  Calc.const X (flag p)

theorem Test.not (h : Test X P) : Test X (fun a => ¬P a) := by
  apply ((Calc.const X 1).sub h).congr
  intro a
  by_cases hp : P a <;> simp [hp]

theorem Test.and (h : Test X P) (k : Test X Q) : Test X (fun a => P a ∧ Q a) := by
  apply (Calc.mul h k).congr
  intro a
  by_cases hp : P a <;> simp [hp]

theorem Test.or (h : Test X P) (k : Test X Q) : Test X (fun a => P a ∨ Q a) := by
  exact (h.not.and k.not).not.congr fun a => by tauto

theorem Calc.ne_zero (h : Calc X f) : Test X (fun a => f a ≠ 0) := by
  apply (h.div h).congr
  intro a
  by_cases hz : f a = 0
  · simp [hz]
  · simp [hz,Nat.div_self (Nat.pos_of_ne_zero hz)]

theorem Calc.lt (h : Calc X f) (k : Calc X g) : Test X (fun a => f a < g a) :=
  (k.sub h).ne_zero.congr (fun _ => by omega)
theorem Calc.le (h : Calc X f) (k : Calc X g) : Test X (fun a => f a ≤ g a) :=
  (k.lt h).not.congr (fun _ => by omega)
theorem Calc.eq (h : Calc X f) (k : Calc X g) : Test X (fun a => f a = g a) :=
  ((h.le k).and (k.le h)).congr (fun _ => by omega)
theorem Calc.dvd (h : Calc X f) (k : Calc X g) : Test X (fun a => f a ∣ g a) :=
  ((k.mod h).eq (Calc.const X 0)).congr (fun _ => Nat.dvd_iff_mod_eq_zero.symm)

theorem Test.ite [DecidablePred P] (h : Test X P) (hf : Calc X f) (hg : Calc X g) :
    Calc X (fun a => if P a then f a else g a) := by
  refine ((Calc.mul h hf).add (Calc.mul h.not hg)).congr ?_
  intro a
  by_cases hp : P a <;> simp [hp]

def Context.pull (X : Context α) (π : β → α) : Context β :=
  ⟨fun b => X.input (π b),fun b => X.bit (π b),X.span,fun b => X.holds (π b),X.keep⟩

theorem pull_ext (X : Context α) (π : β → α) : Extends (X.pull π) X π :=
  ⟨le_rfl,fun _ => rfl,fun _ _ h => h⟩

abbrev Context.restrict (X : Context α) (P : α → Prop) : Context (Subtype P) :=
  X.pull Subtype.val

theorem Extends.subtype (e : Extends Y X π) (h : ∀ b, P (π b)) :
    Extends Y (X.restrict P) (fun b => ⟨π b,h b⟩) :=
  ⟨e.span,e.input,e.holds⟩

theorem on_subset (X : Context α) (P : α → Prop) : Extends (X.restrict P) X Subtype.val :=
  pull_ext _ _

theorem Print.mask [DecidablePred P] (h : Test X P)
    (k : Print (X.restrict P) (fun a => u a.val)) :
    Print X (fun a => if P a then u a else []) := by
  have hh : Calc X (fun a => flag (P a)) := h
  refine (Print.loop hh (fun a _ => u a) ?_).congr ?_
  · intro β Y π e i hi lt
    have hp (b) : P (π b) := by
      by_contra hn
      simpa [hn] using lt b
    exact k.lift (e.subtype hp)
  · intro a
    by_cases hp : P a <;> simp [hp,prints]

end Lax334601Proofs.Machine
