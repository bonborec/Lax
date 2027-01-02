import Lax715214Proofs.BandActivation

namespace Lax715214Proofs.Band

open Node Finset Lax528502Proofs.SequenceRelations BandwidthBudget
open scoped Classical

variable {N : ℕ} [NeZero N] {D : Spec N} {R : Rel (Vertex N)} {ρ : Var N → Bool}

def ordinary (ρ : Var N → Bool) := tags id (key ρ) (id : Guard N → Guard N)
def paired (ρ : Var N → Bool) := tags Prod.fst (key ρ) (id : Guard N → Guard N)
def slotted (ρ : Var N → Bool) := tags Prod.fst (key ρ) (Prod.fst : Guard N → Slot N)

theorem no_joined {X Y : Type} {f : Signal N → X} {g : Triple N → Y}
    (le : Ref R (tags f g id)) : Paid R := by
  intro x j
  have e := le j
  simp [tags,By,label] at e

theorem make_choices (sat : Sat D ρ) : Run (Edge D) threshold Eq (ordinary ρ) := by
  have e : Equivalence (ordinary ρ) := tags_eqv ..
  apply run_between ⟨Eq.refl,Eq.symm,Eq.trans⟩ e (fun x y p => p ▸ e.refl _)
  intro r eq _ upper
  have sub : Ref (ordinary ρ) (slotted ρ) :=
    tag_ref (fun _ _ h => by have := congrArg Prod.fst h; exact this) (fun _ _ e => e) (fun _ _ h => by have := congrArg Prod.fst h; exact this)
  have fine := upper.trans sub
  apply early_safe (control_of eq fine) sat (fine_of fine) (no_joined upper)
  intro x p
  have := upper p
  simp [ordinary,tags,By,label] at this

def signalTime (p : Pos N) : ℕ := p.1.val

theorem make_pairs (sat : Sat D ρ) : Run (Edge D) threshold (ordinary ρ) (paired ρ) := by
  let f (i : ℕ) := tags (foldAt signalTime i) (key ρ) id
  have first : f 0 = ordinary ρ := by simp [f,ordinary]
  have last : f (N*4) = paired ρ := tag_signals (fun x => x.1.isLt)
  rw [← first,← last]
  apply run_stages
  intro i _
  have sub : Ref (f i) (f (i+1)) :=
    tag_ref (fold_mono _ (Nat.le_succ i)) (fun _ _ e => e) (fun _ _ e => e)
  apply run_between (tags_eqv ..) (tags_eqv ..) sub
  intro r eq lower upper
  have refineSlots : Ref (f (i+1)) (slotted ρ) :=
    tag_ref (fun _ _ h => by have := congrArg Prod.fst h; exact this) (fun _ _ e => e) (fun _ _ h => by have := congrArg Prod.fst h; exact this)
  have fine := upper.trans refineSlots
  apply early_safe (control_of eq fine) sat (fine_of fine) (no_joined upper)
  intro p h
  have small : signalTime p < i+1 := (foldPair _ _ _).mp (Node.sig.inj (upper h))
  refine ⟨done_of lower,fun q hq => lower ?_⟩
  have prior := (in_prev.mp hq).1
  apply congrArg Node.sig
  apply (foldPair signalTime i q).mpr
  unfold signalTime at *
  omega

theorem merge_slots (sat : Sat D ρ) : Run (Edge D) threshold (paired ρ) (slotted ρ) := by
  let f (i : ℕ) := tags Prod.fst (key ρ) (foldAt activation i)
  have first : f 0 = paired ρ := by simp [f,paired]
  have last : f (24000*N+1) = slotted ρ := tag_guards activation_lt
  rw [← first,← last]
  apply run_stages
  intro i _
  have sub : Ref (f i) (f (i+1)) :=
    tag_ref (fun _ _ e => e) (fun _ _ e => e) (fold_mono _ (Nat.le_succ i))
  apply run_between (tags_eqv ..) (tags_eqv ..) sub
  intro r eq lower upper
  have refineSlots : Ref (f (i+1)) (slotted ρ) :=
    tag_ref (fun _ _ e => e) (fun _ _ e => e) (fun _ _ h => by have := congrArg Prod.fst h; exact this)
  have fine := upper.trans refineSlots
  have aligned := aligned_of lower
  have paid : Paid r := by
    apply activation_paid aligned
    intro x y j lt
    have small : activation x < i+1 := (foldPair _ _ _).mp (Node.gd.inj (upper j))
    apply lower
    exact congrArg Node.gd ((foldPair activation i y).mpr (by omega))
  exact early_safe (control_of eq fine) sat (fine_of fine) paid
    (fun _ _ => ⟨done_of lower,fun q _ => aligned q⟩)

theorem early (sat : Sat D ρ) : Run (Edge D) threshold Eq (slotted ρ) :=
  ((make_choices sat).trans (make_pairs sat)).trans (merge_slots sat)

end Lax715214Proofs.Band
