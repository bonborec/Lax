import Lax715214Proofs.BandRun
import Lax715214.BandwidthHardness
import Lax528502Proofs.ColoringFields

namespace Lax715214Proofs.Band.Check

open Lax228581.TwinWidth Lax715214.BandwidthHardness
open Lax528502Proofs.SequenceRelations Lax528502Proofs.CertificateTape
open Lax528502Proofs.ColoringFields (field)
open Lax528502.ContractionInput
open Finset
open scoped Classical

variable {V : Type} {E R : Rel V} {d : ℕ}

/-- A row of the witness labels the red neighbors injectively by
integers below the proposed width. -/
def Labels (E R : Rel V) (x : V) (f : V → ℕ) (d : ℕ) : Prop :=
  (∀ y, mixed E R x y → f y < d) ∧
  ∀ y z, mixed E R x y → mixed E R x z → f y = f z → R y z

theorem Labels.cap {x : V} {f : V → ℕ} (h : Labels E R x f d) : Cap R (mixed E R x) d := by
  simpa only [card_range] using cap_fibers (range d) f
    (p := mixed E R x) (fun y hy => mem_range.mpr (h.1 y hy)) h.2

theorem labels_exist (x : V) (eq : Equivalence R) (h : Fits E R d) (pos : 0 < d) :
    ∃ f : V → ℕ, (∀ y, f y < d) ∧ Labels E R x f d := by
  obtain ⟨s,le,sel⟩ := h x
  let : Nonempty V := ⟨x⟩
  choose! g hg hr using sel
  let f (y : V) := if hy : mixed E R x y then (s.equivFin ⟨g y,hg _ hy⟩).val else 0
  have bound (y) : f y < d := by
    unfold f
    split
    · exact lt_of_lt_of_le (Fin.isLt _) le
    · exact pos
  refine ⟨f,bound,fun y _ => bound y,fun y z hy hz h => ?_⟩
  simp only [f,dif_pos hy,dif_pos hz,Fin.val_inj,Equiv.apply_eq_iff_eq,Subtype.mk.injEq] at h
  exact eq.trans (hr y hy) (eq.symm (by rw [h]; exact hr z hz))

def order (w : List ℕ) := field w 0
def stop (w : List ℕ) := 1 + order w * order w
def steps (w : List ℕ) := field w (stop w + 1)
def edge (w : List ℕ) (a b : ℕ) := field w (1 + (a * order w + b))
def datum (w : List ℕ) (i a b : ℕ) :=
  field w (stop w + 1 + (1 + (i*(order w*order w) + (a*order w + b))))
def label (w : List ℕ) (i a b : ℕ) := datum w i a b / 2
abbrev Vertex (w : List ℕ) := Fin (order w)
def edges (w : List ℕ) (a b : Vertex w) := edge w a b = 1
def part (w : List ℕ) (i : ℕ) (a b : Vertex w) := 2 * label w i a b < datum w i a b

structure Valid (w : List ℕ) : Prop where
  size : order w ≤ w.length
  stages : steps w + 1 ≤ w.length
  inside : stop w < w.length
  delimiter : w.getD (stop w) 0 = 0
  bits : ∀ a b : Vertex w, edge w a b ≤ 1
  irref : ∀ a, ¬ edges w a a
  symm : ∀ a b, edges w a b → edges w b a
  layout : ∀ a b, edges w a b → Nat.dist a.val b.val ≤ 600000000
  start : same (part w 0) Eq
  finish : ∀ a b, part w (steps w) a b
  next : ∀ i < steps w, merges (part w i) (part w (i+1))
  bound : ∀ i ≤ steps w, ∀ a, Labels (edges w) (part w i) a (fun b => label w i a b) 16383

theorem empty : ¬ Valid [] := by
  intro h
  exact Nat.not_lt_zero _ h.inside

theorem cell_lt {n : ℕ} (a b : Fin n) : a.val*n+b.val < n*n := by
  have h := Nat.mul_le_mul_right n a.isLt
  rw [Nat.succ_mul] at h
  omega

theorem graph_eq {n : ℕ} (G : SimpleGraph (Fin n)) (xs : List ℕ)
    (len : xs.length = 1+n*n) (hd : xs.getD 0 0 = n)
    (cell : ∀ a b : Fin n, xs.getD (1+(a.val*n+b.val)) 0 = if G.Adj a b then 1 else 0) :
    xs = graph (Equiv.refl _) G := by
  open Lax528502Proofs.MatrixRead in
    apply List.ext_getElem (by simp [graph,matrix_length,len,Nat.add_comm])
    intro j hl hr
    rw [@List.getElem_eq_getD _ _ _ hl 0,@List.getElem_eq_getD _ _ _ hr 0]
    cases j with
    | zero => exact hd
    | succ j =>
      have lt : j < n*n := by omega
      have hn : 0 < n := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at lt
      let a : Fin n := ⟨j/n,(Nat.div_lt_iff_lt_mul hn).mpr lt⟩
      let b : Fin n := ⟨j%n,Nat.mod_lt _ hn⟩
      have row : j = a.val*n+b.val := (Nat.div_add_mod' ..).symm
      rw [row,Nat.add_comm _ 1,cell,Nat.add_comm 1]
      exact (matrix_get G.Adj a b).symm

theorem sound (xs ys : List ℕ) (h : Valid (pack xs ys)) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), xs = graph (Equiv.refl _) G ∧
      LayoutHasBandwidthAtMost G 600000000 ∧ HasTwinWidthAtMost G 16383 := by
  let w := pack xs ys
  let G : SimpleGraph (Vertex w) := ⟨edges w,⟨h.symm⟩,⟨h.irref⟩⟩
  have t : Series G.Adj 16383 (part w) (steps w) :=
    ⟨h.start,h.finish,h.next,fun i hi x => (h.bound i hi x).cap⟩
  have len : xs.length = stop w :=
    ((Lax528502Proofs.ColoringFields.boundary xs ys _ h.inside).mp h.delimiter).symm
  have read (i : ℕ) (hi : i < stop w) : xs.getD i 0 = field w i :=
    (Lax528502Proofs.ColoringFields.raw_entry xs ys i (len ▸ hi)).symm
  refine ⟨_,G,graph_eq G xs len (read 0 (by unfold stop; omega)) ?_,h.layout,⟨(sequence_of t).choose⟩⟩
  intro a b
  have bit : edge w a b ≤ 1 := h.bits a b
  rw [read _ (by have := cell_lt a b; unfold stop; omega)]
  change edge w a b = if G.Adj a b then 1 else 0
  split
  · assumption
  · rename_i e
    change edge w a b ≠ 1 at e
    omega

end Lax715214Proofs.Band.Check
