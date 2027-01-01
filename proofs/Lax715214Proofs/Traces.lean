import Lax715214Proofs.Scripts
import Lax715214Proofs.Words

/-! A trace consists of the current frame and a stack of previous
frames. The tag next to a previous frame gives the maximum permitted
drop in the local partition size on the way to its successor. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}

abbrev Trace := Frame × List (ℕ × Frame)
def first (f : Frame) : Trace := (f,[])
def push (t : Trace) (a : ℕ) (g : Frame) : Trace := (g,(a,t.1)::t.2)
def frames (t : Trace) : Finset Frame := insert t.1 (t.2.toFinset.image Prod.snd)
def traces (F : Finset Frame) (n : ℕ) : Finset Trace :=
  F ×ˢ words (range 2 ×ˢ F) n

/-- A child can remain at the same position in a synchronization.
Its silent steps are handled separately. -/
def ReadStep (t u : Trace) (a : ℕ) :=
  a ≤ 1 ∧ ((u = t ∧ a = 0) ∨ u = push t a u.1)

/-- A silent step of the parent is absorbed without extending the stack. -/
def WriteStep (t u : Trace) (a : ℕ) :=
  a ≤ 1 ∧ (u = t ∨ u = push t a u.1)

variable {r s t u : Trace} {a b : ℕ}

theorem mem_current (t : Trace) : t.1 ∈ frames t := mem_insert_self _ _

@[simp] theorem frames_first (f : Frame) : frames (first f) = {f} := by simp [frames,first]
@[simp] theorem frames_push (t : Trace) (a : ℕ) (g : Frame) :
    frames (push t a g) = insert g (frames t) := by simp [frames,push]

theorem push_inj {f g : Frame} : push t a f = push u b g ↔ t = u ∧ a = b ∧ f = g := by
  obtain ⟨x,l⟩ := t
  obtain ⟨y,k⟩ := u
  simp only [push,Prod.mk.injEq,List.cons.injEq];tauto

theorem WriteStep.frames_le (h : WriteStep t u a) : frames t ⊆ frames u := by
  rcases h.2 with rfl|e
  · exact Subset.rfl
  conv_rhs => rw [e,frames_push]
  exact subset_insert _ _

theorem mem_traces {F : Finset Frame} {n : ℕ} :
    t ∈ traces F n ↔ frames t ⊆ F ∧ t.2.length ≤ n ∧ ∀ z ∈ t.2, z.1 ≤ 1 := by
  simp only [traces,mem_product,mem_words,mem_range,Nat.lt_succ_iff,frames,insert_subset_iff,
    image_subset_iff,List.mem_toFinset,forall_and]
  tauto

variable {H : History E V} {i j m n : ℕ}

/-- Drop on a particular step in the projected history. -/
def spent (H : History E V) (X : Vertices) (i : ℕ) :=
  (restrict (H.part i) X).card - (restrict (H.part (i+1)) X).card

theorem spent_le (H : History E V) (X : Vertices) (i : ℕ) : spent H X i ≤ 1 :=
  Nat.sub_le_iff_le_add'.mpr (((H.move i).restrict (H.parts i) X).advance
    ((H.parts i).arbitrary X)).2

theorem spent_eq (H : History E V) (X : Vertices) (i : ℕ) :
    (restrict (H.part i) X).card = (restrict (H.part (i+1)) X).card + spent H X i :=
  (Nat.add_sub_of_le (((H.refines (Nat.le_succ i)).restrict X).card
    ((H.parts _).arbitrary X) ((H.parts _).arbitrary X))).symm

/-- Project the interval starting at time i, recording only changes. -/
def pathWord (H : History E V) (X : Vertices) (w : ℕ → Frame) (i : ℕ) : ℕ → Trace
  | 0 => first (w i)
  | j+1 =>
    let t := pathWord H X w i j
    if w (i+j) = w (i+j+1) then t else push t (spent H X (i+j)) (w (i+j+1))

variable {w : ℕ → Frame}

@[simp] theorem pathWord_current (H : History E V) (X : Vertices) (w : ℕ → Frame) (i j : ℕ) :
    (pathWord H X w i j).1 = w (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pathWord]
    split
    · exact ih.trans (by assumption)
    · rfl

theorem pathWord_read (H : History E V) (X : Vertices) (w : ℕ → Frame) (i j : ℕ) :
    ∃ a ≤ spent H X (i+j), ReadStep (pathWord H X w i j) (pathWord H X w i (j+1)) a := by
  rw [pathWord]
  split
  · exact ⟨0,Nat.zero_le _,Nat.zero_le _,.inl ⟨rfl,rfl⟩⟩
  exact ⟨_,le_rfl,spent_le _ _ _,.inr rfl⟩

theorem pathWord_write (H : History E V) (X : Vertices) (w : ℕ → Frame) (i j : ℕ) :
    WriteStep (pathWord H X w i j) (pathWord H X w i (j+1)) (spent H X (i+j)) := by
  rw [pathWord]
  split
  · exact ⟨spent_le _ _ _,.inl rfl⟩
  exact ⟨spent_le _ _ _,.inr rfl⟩

theorem pathWord_all {p : Frame → Prop} (H : History E V) (X : Vertices)
    (h : ∀ l ≤ j, p (w (i+l))) : ∀ f ∈ frames (pathWord H X w i j), p f := by
  induction j with
  | zero =>
    simpa [pathWord] using h 0 le_rfl
  | succ j ih =>
    have prev := ih fun l k => h _ (Nat.le_succ_of_le k)
    rw [pathWord]
    split
    · exact prev
    rw [frames_push]
    intro f m
    rcases mem_insert.mp m with rfl|m
    · exact h _ le_rfl
    exact prev _ m

theorem faults_step (n : ℕ) (u : ℕ → Prop) :
    (faults (n+1) u).card = if u n then (faults n u).card else (faults n u).card + 1 := by
  by_cases h : u n <;> simp [faults,range_add_one,filter_insert,h,card_insert_of_notMem]

theorem pathWord_length (H : History E V) (X : Vertices) (w : ℕ → Frame) (i j : ℕ) :
    (pathWord H X w i j).2.length ≤ (faults (i+j) fun k => w k = w (k+1)).card := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [Nat.add_succ i j,faults_step,pathWord]
    split
    · simpa only [if_pos (by assumption : w (i+j) = w (i+j+1))] using ih
    simpa only [if_neg (by assumption : ¬w (i+j) = w (i+j+1)),push,List.length_cons] using
      Nat.succ_le_succ ih

theorem pathWord_mem {F : Finset Frame} (H : History E V) (X : Vertices)
    (hw : ∀ l, w l ∈ F) (z : Changes n w) (i j : ℕ) :
    pathWord H X w i j ∈ traces F n := by
  refine mem_traces.mpr ⟨pathWord_all _ _ (fun l _ => hw _) ,
    (pathWord_length _ _ _ _ _).trans (z _),?_⟩
  induction j with
  | zero => simp [pathWord,first]
  | succ j ih =>
    rw [pathWord]
    split
    · exact ih
    simp only [push,List.forall_mem_cons]
    exact ⟨spent_le _ _ _,ih⟩

end
end Lax715214Proofs
