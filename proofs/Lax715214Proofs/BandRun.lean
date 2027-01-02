import Lax715214Proofs.BandSeries

namespace Lax715214Proofs.Band

open Lax228581.TwinWidth
open Lax528502Proofs.PartitionStages Lax528502Proofs.SequenceRelations
open Finset
open scoped Classical

variable {V X : Type} {E R U T : Rel V} {d m : ℕ}

theorem Series.pull {r : ℕ → Rel V} (h : Series E d r m) (e : X ≃ V) :
    Series (fun x y => E (e x) (e y)) d (fun i x y => r i (e x) (e y)) m := by
  refine ⟨fun x y => (h.starts _ _).trans e.injective.eq_iff,
    fun x y => h.ends _ _,?_,fun i hi => (h.degrees i hi).pull e⟩
  intro i hi
  obtain ⟨a,b,ne,step⟩ := h.steps i hi
  refine ⟨e.symm a,e.symm b,by simpa using ne,fun x y => ?_⟩
  simpa only [joined,Equiv.apply_symm_apply] using step (e x) (e y)

theorem relabel [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    {G : SimpleGraph V} {H : SimpleGraph X} (e : X ≃ V)
    (adj : ∀ x y, H.Adj x y ↔ G.Adj (e x) (e y))
    (h : HasTwinWidthAtMost G d) : HasTwinWidthAtMost H d := by
  obtain ⟨s⟩ := h
  have t := (series_of G s).pull e
  rw [← rel_ext adj] at t
  exact ⟨(sequence_of t).choose⟩

theorem fits_eq (E : Rel V) (d : ℕ) : Fits E Eq d := by
  intro x
  apply cap_empty
  rintro y ⟨_,⟨a,b,rfl,rfl,n⟩,⟨c,e,rfl,rfl,h⟩⟩
  exact n h

theorem joined_eqv (eq : Equivalence R) (a b : V) :
    Equivalence (joined R a b) := by
  have lift {x y} (h : R x y) (k : R y a ∨ R y b) : R x a ∨ R x b :=
    k.imp (eq.trans h) (eq.trans h)
  refine ⟨fun x => .inl (eq.refl x),?_,?_⟩
  · intro x y h
    exact h.imp eq.symm And.symm
  · rintro x y z (xy|⟨hx,hy⟩) (yz|⟨hy',hz⟩)
    · exact .inl (eq.trans xy yz)
    · exact .inr ⟨lift xy hy',hz⟩
    · exact .inr ⟨hx,lift (eq.symm yz) hy⟩
    · exact .inr ⟨hx,hz⟩

def Ref (R U : Rel V) : Prop := ∀ ⦃x y⦄, R x y → U x y

theorem Ref.trans (a : Ref R T) (b : Ref T U) : Ref R U := fun _ _ h => b (a h)

theorem Ref.eq_of (a : Ref R T) (b : Ref T R) : R = T :=
  rel_ext fun _ _ => ⟨fun h => a h,fun h => b h⟩

theorem joined_ref {a b : V} (eq : Equivalence U) (le : Ref R U) (ab : U a b) :
    Ref (joined R a b) U := by
  have h {x} (hx : R x a ∨ R x b) : U x b :=
    hx.elim (fun h => eq.trans (le h) ab) (fun h => le h)
  rintro x y (r | ⟨u,v⟩)
  · exact le r
  · exact eq.trans (h u) (eq.symm (h v))

inductive Run (E : Rel V) (d : ℕ) (R : Rel V) : Rel V → Prop
  | nil : Run E d R R
  | snoc {T U : Rel V} : Run E d R T → merges T U → Fits E U d → Run E d R U

theorem Run.trans (a : Run E d R T) (b : Run E d T U) : Run E d R U := by
  induction b with
  | nil => exact a
  | snoc _ h g ih => exact ih.snoc h g

theorem Run.chain (h : Run E d R U) (init : Fits E R d) :
    ∃ (m : ℕ) (r : ℕ → Rel V), r 0 = R ∧ r m = U ∧
      (∀ i < m, merges (r i) (r (i+1))) ∧ (∀ i ≤ m, Fits E (r i) d) := by
  induction h with
  | nil => exact ⟨0,fun _ => R,rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ => init⟩
  | @snoc T U _ h g ih =>
    obtain ⟨m,r,a,b,c,k⟩ := ih
    refine ⟨m+1,fun i => if i ≤ m then r i else U,by simpa using a,by simp,?_,?_⟩
    · intro i hi
      by_cases e : i = m
      · subst i
        simpa [b] using h
      · simpa only [if_pos (show i ≤ m by omega),if_pos (show i+1 ≤ m by omega)] using c i (by omega)
    · intro i hi
      dsimp only
      split
      · exact k i (by assumption)
      · exact g

theorem Run.width [Fintype V] [DecidableEq V] {G : SimpleGraph V} (h : Run G.Adj d Eq U)
    (last : ∀ x y, U x y) : HasTwinWidthAtMost G d := by
  obtain ⟨m,r,a,b,c,k⟩ := h.chain (fits_eq _ _)
  have t : Series G.Adj d r m := ⟨by rw [a]; exact fun _ _ => Iff.rfl,by rw [b]; exact last,c,k⟩
  exact ⟨(sequence_of t).choose⟩

theorem run_between [Fintype V] (eq : Equivalence R) (eu : Equivalence U) (le : Ref R U)
    (safe : ∀ T, Equivalence T → Ref R T → Ref T U → Fits E T d) : Run E d R U := by
  let size (r : Rel V) := (univ.filter fun p : V × V => ¬r p.1 p.2).card
  induction n : size R using Nat.strong_induction_on generalizing R with
  | h v ih =>
    by_cases rev : Ref U R
    · rw [le.eq_of rev]
      exact .nil
    unfold Ref at rev
    push Not at rev
    obtain ⟨a,b,hab,ne⟩ := rev
    let T := joined R a b
    have et := joined_eqv eq a b
    have rt : Ref R T := fun _ _ h => .inl h
    have tu := joined_ref eu le hab
    have lt : size T < v := by
      rw [← n]
      apply card_lt_card
      constructor
      · intro p hp
        simp only [mem_filter,mem_univ,true_and] at *
        exact fun h => hp (rt h)
      · intro sub
        have h := sub (x := (a,b)) (by simp [ne])
        exact (mem_filter.mp h).2 (.inr ⟨.inl (eq.refl _),.inr (eq.refl _)⟩)
    have one : Run E d R T :=
      Run.nil.snoc ⟨a,b,ne,fun _ _ => Iff.rfl⟩ (safe _ et rt tu)
    exact one.trans (ih _ lt et tu (fun r er tr ru => safe _ er (rt.trans tr) ru) rfl)

theorem run_stages {f : ℕ → Rel V} (n : ℕ)
    (step : ∀ i < n, Run E d (f i) (f (i+1))) : Run E d (f 0) (f n) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact (ih (fun i hi => step i (by omega))).trans (step n (by omega))

def By (f : V → X) : Rel V := fun x y => f x = f y

theorem by_equiv (f : V → X) : Equivalence (By f) :=
  ⟨fun _ => rfl,Eq.symm,Eq.trans⟩

end Lax715214Proofs.Band
