import Lax715214Proofs.BandSlots
import Lax715214Proofs.BandRun

namespace Lax715214Proofs.Band

open Finset
open scoped Classical

set_option genSizeOfSpec false in
inductive Node (A B C : Type) where
  | sig (s : A)
  | tri (t : B)
  | gd (g : C)
  deriving DecidableEq, Fintype

abbrev Vertex (N : ℕ) := Node (Signal N) (Triple N) (Guard N)

open Node

variable {N : ℕ} [NeZero N] {D : Spec N} {o : Owner N} {g h : Guard N} {u v : Vertex N}

def Plain (v : Vertex N) : Prop := ∀ g, v ≠ gd g

omit [NeZero N] in
@[simp] theorem plain_sig (s : Signal N) : Plain (sig s) := fun _ h => by cases h
omit [NeZero N] in
@[simp] theorem plain_tri (t : Triple N) : Plain (tri t) := fun _ h => by cases h
omit [NeZero N] in
@[simp] theorem not_plain (a : Guard N) : ¬Plain (gd a) := fun h => h _ rfl

theorem plain_cases (h : Plain v) : (∃ s, v = sig s) ∨ ∃ t, v = tri t := by
  cases v <;> simp_all

def serves : Owner N → Vertex N → Prop
  | .single s, .sig t => t = s
  | .shared p, .sig t => t.1 = p
  | .choice t, .tri u => u.1 = t.1 ∧ (t.2 = none ∨ u.2 = t.2)
  | _, _ => False

def attached (D : Spec N) (g : Guard N) (v : Vertex N) : Prop :=
  ∃ o, g ∈ pad D o ∧ serves o v

theorem attach_iff (a : g ∈ pad D o) (v : Vertex N) : attached D g v ↔ serves o v := by
  constructor
  · rintro ⟨q,b,c⟩
    rwa [pad_unique a b]
  · exact fun h => ⟨o,a,h⟩

theorem attached_sig (g : Guard N) (s : Signal N) :
    attached D g (sig s) ↔ g ∈ pad D (.single s) ∨ g ∈ pad D (.shared s.1) := by
  constructor
  · rintro ⟨o,m,e⟩
    cases o <;> simp only [serves] at e
    · exact .inl (e.symm ▸ m)
    · exact .inr (by rwa [e])
  · rintro (m|m)
    · exact ⟨_,m,rfl⟩
    · exact ⟨_,m,rfl⟩

theorem attached_tri (g : Guard N) (t : Triple N) :
    attached D g (tri t) ↔ g ∈ pad D (.choice (t.1,none)) ∨ g ∈ pad D (.choice t) := by
  constructor
  · rintro ⟨o,m,e⟩
    cases o with
    | choice u =>
      change t.1 = u.1 ∧ (u.2 = none ∨ t.2 = u.2) at e
      rcases e with ⟨h,a|a⟩
      · exact .inl (by rw [show (t.1,(none : Option Bool)) = u from Prod.ext h a.symm]; exact m)
      · exact .inr (by rw [show t = u from Prod.ext h a]; exact m)
    | _ => contradiction
  · rintro (m|m)
    · exact ⟨_,m,rfl,.inl rfl⟩
    · exact ⟨_,m,rfl,.inr rfl⟩

def Edge (D : Spec N) : Vertex N → Vertex N → Prop
  | .sig s, .sig t => link s.1 t.1 ∧ s.2 = t.2
  | .sig s, .tri t | .tri t, .sig s => testEdge D s t
  | .tri _, .tri _ => False
  | .gd a, .gd b => guardEdge a b
  | .gd g, v | v, .gd g => attached D g v

theorem edge_symm (h : Edge D u v) : Edge D v u := by
  cases u <;> cases v <;> try exact h
  · exact ⟨link_symm h.1,h.2.symm⟩
  · exact guard_symm h

theorem edge_comm (D : Spec N) (u v : Vertex N) : Edge D u v ↔ Edge D v u :=
  ⟨edge_symm,edge_symm⟩

theorem no_loop (D : Spec N) (v : Vertex N) : ¬Edge D v v := by
  cases v
  · exact fun h => link_ne h.1 rfl
  · exact id
  · exact fun h => guard_ne h rfl

def graph (D : Spec N) : SimpleGraph (Vertex N) :=
  ⟨Edge D,⟨fun _ _ h => edge_symm h⟩,⟨no_loop D⟩⟩

theorem gd_plain (D : Spec N) (g : Guard N) (h : Plain v) :
    Edge D (gd g) v ↔ attached D g v := by
  cases v <;> first | exact Iff.rfl | exact (not_plain _ h).elim

theorem plain_gd (D : Spec N) (g : Guard N) (h : Plain v) :
    Edge D v (gd g) ↔ attached D g v :=
  (edge_comm D _ _).trans (gd_plain D g h)

theorem gd_pad (a : g ∈ pad D o) (h : Plain v) : Edge D (gd g) v ↔ serves o v :=
  (gd_plain D g h).trans (attach_iff a v)

theorem pad_gd (a : g ∈ pad D o) (h : Plain v) : Edge D v (gd g) ↔ serves o v :=
  (plain_gd D g h).trans (attach_iff a v)

def rail : Vertex N → Rail N
  | .sig s => location s.1.1 s.2
  | .tri t => t.1.1
  | .gd g => groupRail g.1.1

def site (u : Vertex N) : Cell N := (rail u).1

theorem serves_cell (s : serves o v) : site v = (home o).1 := by
  cases o <;> cases v <;> simp only [serves,site,rail,home,location] at * <;> grind

theorem attached_cell (a : attached D g v) : site (gd g) = site v := by
  obtain ⟨o,p,s⟩ := a
  exact (pad_cell p).trans (serves_cell s).symm

theorem shared_first {p : Pos N} (a : g ∈ pad D (.shared p)) : p.1.val = 0 := by
  have pos := (card_pos (s := pad D (.shared p))).mpr ⟨g,a⟩
  rw [pad_card,amount] at pos
  split at pos <;> omega

theorem attached_place (a : attached D g v) : place D.cols (rail (gd g)) = place D.cols (rail v) := by
  obtain ⟨o,p,s⟩ := a
  refine (pad_place p).trans ?_
  cases o with
  | single t =>
    cases v <;> simp only [serves,home,rail] at *
    grind
  | choice t =>
    cases v <;> simp only [serves,home,rail] at *
    grind
  | shared t =>
    have h := shared_first p
    have e : (cell t.1).val = 0 := by simp [cell,h]
    cases v with
    | sig y =>
      change y.1 = t at s
      exact align_start D _ _ e (by simp [rail,location,s,e])
    | _ => contradiction

theorem edge_place (h : Edge D u v) :
    Nat.dist (place D.cols (rail u)) (place D.cols (rail v)) ≤ 2 := by
  have test (s : Signal N) (t : Triple N) (e : testEdge D s t) :
      Nat.dist (place D.cols (rail (sig s))) (place D.cols (rail (tri t))) ≤ 2 := by
    obtain ⟨l,m,e,h,_⟩ := e
    simp only [rail,e,h]
    exact (D.aligned _ _ m).trans (by decide)
  have pd (a : Guard N) (y : Vertex N) (e : attached D a y) :
      Nat.dist (place D.cols (rail (gd a))) (place D.cols (rail y)) ≤ 2 := by
    rw [attached_place e,Nat.dist_self]; decide
  cases u <;> cases v
  · exact align_step D _ _ h.2 (link_near h.1)
  · exact test _ _ h
  · rw [Nat.dist_comm]; exact pd _ _ h
  · rw [Nat.dist_comm]; exact test _ _ h
  · contradiction
  · rw [Nat.dist_comm]; exact pd _ _ h
  · exact pd _ _ h
  · exact pd _ _ h
  · exact close_place D (guard_close h)

end Lax715214Proofs.Band
