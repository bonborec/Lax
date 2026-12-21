import Lax334601Proofs.Chain
import Lax334601Proofs.History

namespace Lax334601Proofs

set_option genSizeOfSpec false
set_option genInjectivity false

open Lax334601.ThreePartition Lax271696.CliqueExpr Body Reduction Chain History
open Role Atom

attribute [local irreducible] Reduction.output
structure Scene (A : Instance) where
  lo : Tree A
  hi : Tree A
  i : Copy
  j : Copy
  k : Copy
  ij : i < j
  jk : j < k
  left : Full lo i
  start : ¬Touch lo j
  finish : Full hi j
  right : ¬Touch hi k
  log : Log (n := N A) (Reduction.graph A) lo hi

namespace Scene
variable {A : Instance}

theorem extract {e : Tree A} (h : ValidFor e (Reduction.graph A)) : Nonempty (Scene A) := by
  obtain ⟨lo,hi,i,j,k,sub,hc,ij,jk,hl,hs,hf,hr⟩ := three h
  exact ⟨⟨lo,hi,i,j,k,ij,jk,hl,hs,hf,hr,(of_path sub hc).some⟩⟩

noncomputable section
variable (s : Scene A)
def time (x : Vertex) := s.log.time (ix A s.j (body x))
def col (t : ℕ) (x : Vertex) := s.log.col (min t s.log.last) (ix A s.j (body x))
def base (t : ℕ) (g : Role) := s.log.col (min t s.log.last) (ix A s.i (dummy g))
def Here (t : ℕ) (x : Vertex) := x ∈ vertices A ∧ s.time x ≤ t
def Extra (t : ℕ) (x : Vertex) :=
  s.Here t x ∧ s.col t x ≠ s.base t (sig A x).1
end

variable {s : Scene A} {x y z u v : Vertex} {t r : ℕ} {g : Role}

theorem time_base (s : Scene A) (g : Role) : s.log.time (ix A s.i (dummy g)) = 0 :=
  (s.log.first _).mpr (s.left _ (dummy_in A g))

theorem time_range (s : Scene A) (hx : x ∈ vertices A) : 0 < s.time x ∧ s.time x ≤ s.log.last :=
  ⟨Nat.pos_of_ne_zero (fun e => s.start ⟨_,body_in hx,(s.log.first _).mp e⟩),
   (s.log.final _).mpr (s.finish _ (body_in hx))⟩

theorem Here.bound (hx : s.Here t x) : s.time x ≤ min t s.log.last :=
  le_min hx.2 (s.time_range hx.1).2

theorem body_edge (s : Scene A) (hx : x ∈ vertices A) (hy : y ∈ vertices A) :
    (Reduction.graph A).Adj (ix A s.j (body x)) (ix A s.j (body y)) ↔ edge A x y := by
  rw [ix_adj _ _ (body_in hx) (body_in hy)]
  simp [adjacent,across,within,layer]

theorem dummy_edge (s : Scene A) (hx : x ∈ vertices A) (g : Role) :
    (Reduction.graph A).Adj (ix A s.i (dummy g)) (ix A s.j (body x)) ↔ g ∈ (sig A x).2 := by
  rw [ix_adj _ _ (dummy_in A g) (body_in hx)]
  have lt : s.i.val < s.j.val := s.ij
  simp [adjacent,across,lt,ne_of_lt lt,signature]

theorem distinguish (s : Scene A) {i j : Copy} {a b : Atom} (ha : a ∈ block A) (hb : b ∈ block A)
    (hi : i < s.k) (hj : j < s.k) (ht : t ≤ s.log.last)
    (pa : s.log.time (ix A i a) ≤ t) (pb : s.log.time (ix A j b) ≤ t)
    (eq : s.log.col t (ix A i a) = s.log.col t (ix A j b)) :
    (signature A a).1 = (signature A b).1 := by
  have aux {l : Copy} {w} (hl : l < s.k) (hw : w ∈ block A) {g} (hg : [g] ∈ tests) :
      (Reduction.graph A).Adj (ix A l w) (ix A s.k (probe [g])) ↔ (signature A w).1 = g := by
    rw [ix_adj _ _ hw (probe_in A hg)]
    have lt : l.val < s.k.val := hl
    simp [adjacent,across,lt,ne_of_lt lt,ne_of_gt lt,not_lt.mpr lt.le,
      show signature A (probe [g]) = (b1,[g]) from rfl]
  have same (g) (hg : g ≠ b1) : (signature A a).1 = g ↔ (signature A b).1 = g := by
    have mem : [g] ∈ tests := by cases g <;> first | contradiction | decide
    have fut : t < s.log.time (ix A s.k (probe [g])) := by
      exact lt_of_not_ge (fun e => s.right ⟨_,probe_in A mem,(s.log.final _).mp (e.trans ht)⟩)
    rw [← aux hi ha mem, ← aux hj hb mem]
    exact ⟨s.log.future pa pb fut ht eq,s.log.future pb pa fut ht eq.symm⟩
  by_cases h : (signature A a).1 = b1
  · by_cases h' : (signature A b).1 = b1
    · exact h.trans h'.symm
    · exact (same _ h').mpr rfl
  · exact ((same _ h).mp rfl).symm

theorem role_eq (hx : s.Here t x) (hy : s.Here t y) (eq : s.col t x = s.col t y) :
    (sig A x).1 = (sig A y).1 :=
  s.distinguish (body_in hx.1) (body_in hy.1) s.jk s.jk (min_le_right _ _) hx.bound hy.bound eq

theorem base_inj (s : Scene A) (t : ℕ) : Function.Injective (s.base t) := by
  intro i j eq
  have lt := lt_trans s.ij s.jk
  exact s.distinguish (dummy_in A i) (dummy_in A j) lt lt (min_le_right _ _)
    (by rw [time_base]; omega) (by rw [time_base]; omega) eq

theorem Extra.off (hx : s.Extra t x) (g : Role) : s.col t x ≠ s.base t g := by
  intro eq
  have hr : (sig A x).1 = g := s.distinguish (body_in hx.1.1) (dummy_in A g) s.jk
    (lt_trans s.ij s.jk) (min_le_right _ _) hx.1.bound (by rw [time_base]; omega) eq
  exact hx.2 (hr.symm ▸ eq)

theorem Extra.back (hx : s.Extra t x) (p : s.time x ≤ r) (le : r ≤ t) : s.Extra r x := by
  have h : s.Here r x := ⟨hx.1.1,p⟩
  refine ⟨h,fun eq => hx.2 ?_⟩
  exact s.log.keep h.bound (by rw [time_base]; omega) (min_le_min_right _ le)
    (min_le_right _ _) eq

theorem Extra.by_read (s : Scene A) (hx : x ∈ vertices A) (hr : g ∈ (sig A x).2) :
    s.Extra (s.time x) x := by
  refine ⟨⟨hx,le_rfl⟩,?_⟩
  have dt := s.time_base g
  have hm := s.time_range hx
  have hc := s.log.cross (dt.trans_lt hm.1) rfl hm.2 ((s.dummy_edge hx g).mpr hr)
  unfold col base
  rw [min_eq_left hm.2]
  intro eq
  have hd := hc.2 (u := ix A s.i (dummy g)) (dt.le.trans hm.1.le)
    ((s.time_base (sig A x).1).le.trans hm.1.le) rfl eq
  rw [ix_adj _ _ (dummy_in A _) (dummy_in A _)] at hd
  simp [adjacent,across,signature,within] at hd

theorem read_ne (hx : s.Here t x) (tx : s.time x = t) (hy : s.Here t y)
    (hr : g ∈ (sig A x).2) (hn : g ∉ (sig A y).2) : s.col t x ≠ s.col t y := by
  subst t
  have dt := s.time_base g
  have hm := s.time_range hx.1
  have hc := s.log.cross (dt.trans_lt hm.1) rfl hm.2 ((s.dummy_edge hx.1 g).mpr hr)
  unfold col
  rw [min_eq_left hm.2]
  intro eq
  exact hn ((s.dummy_edge hy.1 g).mp (hc.2 (dt.le.trans hm.1.le) hy.2 rfl eq))

theorem test_extra (hx : s.Here t x) (tx : s.time x = t) (hy : s.Here t y)
    (hr : (sig A y).1 ∈ (sig A x).2) (hn : ¬edge A y x) : s.Extra t y := by
  subst t
  refine ⟨hy,?_⟩
  have dt := s.time_base (sig A y).1
  have hm := s.time_range hx.1
  have hc := s.log.cross (dt.trans_lt hm.1) rfl hm.2 ((s.dummy_edge hx.1 _).mpr hr)
  unfold col base
  rw [min_eq_left hm.2]
  intro eq
  exact hn ((s.body_edge hy.1 hx.1).mp (hc.2 hy.2 le_rfl eq.symm rfl))

theorem future_ne (hx : s.Here t x) (hy : s.Here t y) (hz : z ∈ vertices A)
    (lt : t < s.time z) (he : edge A x z) (hn : ¬edge A y z) : s.col t x ≠ s.col t y := by
  intro eq
  exact hn ((s.body_edge hy.1 hz).mp (s.log.future hx.bound hy.bound
    ((min_le_left _ _).trans_lt lt) (min_le_right _ _) eq ((s.body_edge hx.1 hz).mpr he)))

theorem cross (hx : s.Here t x) (hy : s.Here t y) (lt : s.time x < t)
    (ty : s.time y = t) (he : edge A x y) :
    s.col t x ≠ s.col t y ∧
    ∀ {u v}, s.Here t u → s.Here t v → s.col t x = s.col t u → s.col t y = s.col t v →
      edge A u v := by
  subst t
  have le := (s.time_range hy.1).2
  have hc := s.log.cross lt rfl le ((s.body_edge hx.1 hy.1).mpr he)
  unfold col
  simp only [min_eq_left le]
  exact ⟨hc.1,fun hu hv eu ev => (s.body_edge hu.1 hv.1).mp (hc.2 hu.2 hv.2 eu ev)⟩

theorem old_extra (hx : s.Here t x) (hy : s.Here t y) (lt : s.time x < t)
    (ty : s.time y = t) (he : edge A x y) (hn : (sig A x).1 ∉ (sig A y).2) :
    s.Extra t x := by
  subst t
  have le := (s.time_range hy.1).2
  have hc := s.log.cross lt rfl le ((s.body_edge hx.1 hy.1).mpr he)
  refine ⟨hx,?_⟩
  unfold col base
  rw [min_eq_left le]
  intro eq
  exact hn ((s.dummy_edge hy.1 _).mp (hc.2
    ((s.time_base (sig A x).1).le.trans (Nat.zero_le _)) le_rfl eq rfl))

theorem new_extra (hx : s.Here t x) (hy : s.Here t y) (lt : s.time x < t)
    (ty : s.time y = t) (he : edge A x y) (hn : (sig A y).1 ∉ (sig A x).2) :
    s.Extra t y := by
  subst t
  have le := (s.time_range hy.1).2
  have hc := s.log.cross lt rfl le ((s.body_edge hx.1 hy.1).mpr he)
  refine ⟨hy,?_⟩
  unfold col base
  rw [min_eq_left le]
  intro eq
  exact hn ((s.dummy_edge hx.1 _).mp (hc.2 lt.le
    ((s.time_base (sig A y).1).le.trans (Nat.zero_le _)) rfl eq).symm)

end Scene
end Lax334601Proofs
