import Lax715214Proofs.Traces

/-! Semantics of a trace. Any number of local silent steps may occur
at a fixed position, including after the last recorded transition. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}
variable {r s t u : Trace} {a b n : ℕ} {P₀ : Family}

inductive Live (E L : Edges) (V X A : Vertices) (P₀ : Family) : Trace → Family → Prop
  | start {f : Frame} (real : Real E L V X A (restrict P₀ X) f) :
      Live E L V X A P₀ (first f) (restrict P₀ X)
  | step {P Q : Family} {t u : Trace} {a : ℕ} (prev : Live E L V X A P₀ t P)
      (write : WriteStep t u a) (move : Advance P Q a)
      (real : Real E L V X A Q u.1) : Live E L V X A P₀ u Q

def Sound (E L : Edges) (V X A : Vertices) (P₀ : Family) (t : Trace) :=
  ∃ P, Live E L V X A P₀ t P

theorem Live.real (z : Live E L V X A P₀ t P) : Real E L V X A P t.1 := by
  cases z with
  | start h => exact h
  | step _ _ _ h => exact h

theorem Live.silent (z : Live E L V X A P₀ t P) (m : Move P Q) (w : Real E L V X A Q t.1) :
    Live E L V X A P₀ t Q :=
  z.step (a := 1) ⟨le_rfl,.inl rfl⟩ (m.advance z.real.parts) w

theorem Live.reach (z : Live E L V V A P₀ t P) (av : A ⊆ V) (p : Parts V P₀)
    (ok : ∀ f ∈ frames t, Root f) : Reach E P₀ P := by
  induction z with
  | start w =>
    rw [p.restrict_self] at w ⊢
    exact .start ((ok _ (mem_current _)).width w av)
  | step prev write move real ih =>
    exact (ih (fun f h => ok f (write.frames_le h))).move
      (move.move prev.real.parts real.parts write.1) ((ok _ (mem_current _)).width real av)

abbrev Trail (E L : Edges) (V X A : Vertices) (f : Frame) :=
  Relation.ReflTransGen (fun P Q => Move P Q ∧ Real E L V X A Q f)

theorem Live.origin (z : Live E L V X A P₀ t P) (e : t.2 = []) :
    Real E L V X A (restrict P₀ X) t.1 ∧ Trail E L V X A t.1 (restrict P₀ X) P := by
  induction z with
  | start w => exact ⟨w,.refl⟩
  | @step P Q t u a prev write move real ih =>
    rcases write.2 with rfl|eq
    · obtain ⟨h,g⟩ := ih e
      exact ⟨h,g.tail ⟨move.move prev.real.parts real.parts write.1,real⟩⟩
    have := congrArg Prod.snd eq
    rw [e] at this
    simp [push] at this

theorem Live.peel (z : Live E L V X A P₀ u Q) (e : u = push t a f) :
    ∃ P R, Live E L V X A P₀ t P ∧ Advance P R a ∧
      Real E L V X A R f ∧ Trail E L V X A f R Q := by
  induction z with
  | start w => simp [first,push] at e
  | @step P Q v u b prev write move real ih =>
    rcases write.2 with rfl|eq
    · obtain ⟨D,R,l,k,w,g⟩ := ih e
      subst u
      exact ⟨_,_,l,k,w,g.tail ⟨move.move prev.real.parts real.parts write.1,real⟩⟩
    obtain ⟨rfl,rfl,rfl⟩ := push_inj.mp (eq.symm.trans e)
    exact ⟨P,Q,prev,move,real,.refl⟩

theorem Live.read (z : Live E L V X A P₀ u Q) (h : ReadStep t u a) :
    ∃ P R, Live E L V X A P₀ t P ∧ Advance P R a ∧
      Real E L V X A R u.1 ∧ Trail E L V X A u.1 R Q := by
  rcases h.2 with ⟨rfl,rfl⟩|e
  · exact ⟨Q,Q,z,.refl _ _,z.real,.refl⟩
  exact z.peel e

theorem Live.follow (z : Live E L V X A P₀ t P)
    (tr : Trail E L V X A t.1 P Q) : Live E L V X A P₀ t Q := by
  induction tr with
  | refl => exact z
  | tail _ h ih => exact ih.silent h.1 h.2

theorem Base.live (p : Parts V P₀) (xv : X ⊆ V)
    (flags : ∀ a ∈ t.2, a.1 ≤ 1) (h : ∀ f ∈ frames t, Base E L V X P₀ f) : Live E L V X X P₀ t (restrict P₀ X) := by
  obtain ⟨g,l⟩ := t
  induction l generalizing g with
  | nil => exact Live.start ((h _ (mem_current _)).real p xv)
  | cons a l ih =>
    obtain ⟨b,f⟩ := a
    have e : (g,(b,f)::l) = push (f,l) b g := rfl
    have old := ih f (fun _ k => flags _ (List.mem_cons_of_mem _ k)) (fun w hw => h w (by rw [e,frames_push];exact mem_insert_of_mem hw))
    exact old.step (a := b) ⟨flags (b,f) (List.mem_cons_self ..),.inr rfl⟩ (.refl _ _) ((h _ (mem_current _)).real p xv)

end
end Lax715214Proofs
