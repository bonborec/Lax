import Lax334601Proofs.Flat.Graph
import Lax334601Proofs.Ordinary.Instance
import Lax334601Proofs.Lift.Iterate

/-!
The flat names of the ordinary graph of an instance. Items are numbered with the small
items first, and the list of all flat names enumerates `qGraph Q`.
-/

namespace Lax334601Proofs.CW7.Flat

set_option autoImplicit false

open Ordinary Lax833301.ThreePartition Lax334601Proofs.CliqueWidth

variable (Q : Instance)

/-- The number of an item: small items first, then the fillers. -/
def itemIdx : Numbers.Item Q → ℕ
  | .inl i => i.val
  | .inr j => 3 * Q.m + j.val

def itemCount : ℕ := 3 * Q.m + (Numbers.count Q - Q.m)

/-- The number of arms of the item with a given number. -/
def itemSize (i : ℕ) : ℕ := if h : i < 3 * Q.m then 2 * Q.size ⟨i, h⟩ else 2 * Q.b

def fjQ : (qJ Q).V → FJ
  | Item.arm i p c => .arm (itemIdx Q i) p.val c
  | Item.hub i => .hub (itemIdx Q i)

abbrev fbQ : (qA Q).B → FB := flatB (Numbers.tree Q) (0, 0) 0
abbrev fwQ : (qA Q).W → FW := flatW (Numbers.tree Q) 0

def jobs : List FJ :=
  (List.range (itemCount Q)).flatMap fun i =>
    (List.range (itemSize Q i)).flatMap (fun p => [.arm i p .red, .arm i p .blue, .arm i p .center])
      ++ [.hub i]

def vertsQ : List FV := vertList (bodies (Numbers.tree Q) (0, 0) 0) (walls (Numbers.tree Q) 0) (jobs Q)

/-- All flat names of the ordinary graph. -/
def baseQ : List Base := baseList 228 (vertsQ Q)

variable {Q}

theorem itemIdx_inj : Function.Injective (itemIdx Q) := by
  rintro (i | i) (j | j) h <;> simp only [itemIdx] at h
  · exact congrArg _ (Fin.ext h)
  · have := i.isLt; omega
  · have := j.isLt; omega
  · exact congrArg _ (Fin.ext (by omega))

theorem itemIdx_lt (i : Numbers.Item Q) : itemIdx Q i < itemCount Q := by
  rcases i with i | j <;> simp only [itemIdx, itemCount]
  · have := i.isLt; omega
  · have := j.isLt; omega

theorem itemSize_idx (i : Numbers.Item Q) : itemSize Q (itemIdx Q i) = Numbers.sizes Q i := by
  rcases i with i | j
  · simp [itemSize, itemIdx, Numbers.sizes, i.isLt]
  · simp [itemSize, itemIdx, Numbers.sizes]

theorem exists_item {i : ℕ} (h : i < itemCount Q) : ∃ it, itemIdx Q it = i := by
  by_cases hi : i < 3 * Q.m
  · exact ⟨.inl ⟨i, hi⟩, rfl⟩
  · refine ⟨.inr ⟨i - 3 * Q.m, ?_⟩, ?_⟩
    · simp only [itemCount] at h; omega
    · simp only [itemIdx]; omega

theorem fjQ_inj : Function.Injective (fjQ Q) := by
  rintro (⟨i, p, c⟩ | i) (⟨j, q, d⟩ | j) h <;> simp only [fjQ, FJ.arm.injEq, FJ.hub.injEq,
    reduceCtorEq] at h
  · obtain ⟨h1, h2, rfl⟩ := h
    obtain rfl := itemIdx_inj h1
    rw [Fin.ext h2]
  · rw [itemIdx_inj h]

theorem fjQ_col (v : (qJ Q).V) : (fjQ Q v).col = (qJ Q).col v := by
  rcases v with ⟨i, p, c⟩ | i <;> rfl

theorem mem_jobs (x : FJ) : x ∈ jobs Q ↔ ∃ v, fjQ Q v = x := by
  simp only [jobs, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_cons,
    List.mem_nil_iff, or_false]
  constructor
  · rintro ⟨i, hi, (⟨p, hp, h⟩ | rfl)⟩
    · obtain ⟨it, rfl⟩ := exists_item hi
      rw [itemSize_idx] at hp
      rcases h with rfl | rfl | rfl
      · exact ⟨.arm it ⟨p, hp⟩ .red, rfl⟩
      · exact ⟨.arm it ⟨p, hp⟩ .blue, rfl⟩
      · exact ⟨.arm it ⟨p, hp⟩ .center, rfl⟩
    · obtain ⟨it, rfl⟩ := exists_item hi
      exact ⟨.hub it, rfl⟩
  · rintro ⟨⟨it, p, c⟩ | it, rfl⟩
    · refine ⟨_, itemIdx_lt it, .inl ⟨p.val, by rw [itemSize_idx]; exact p.isLt, ?_⟩⟩
      cases c <;> simp [fjQ]
    · exact ⟨_, itemIdx_lt it, .inr rfl⟩

theorem nodup_jobs : (jobs Q).Nodup := by
  rw [jobs, List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨?_, by simp, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun p _ => by simp, ?_⟩
      refine List.nodup_range.pairwise_of_forall_ne ?_
      intro a _ b _ ne x hx hy
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with h | h | h <;> injection h <;> omega
    · intro a ha b hb e
      subst e
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
      subst hb
      simp at ha
  · refine List.nodup_range.pairwise_of_forall_ne ?_
    intro a _ b _ ne x hx hy
    have own (i : ℕ) (y : FJ) (hy : y ∈ (List.range (itemSize Q i)).flatMap (fun p =>
        [FJ.arm i p .red, .arm i p .blue, .arm i p .center]) ++ [.hub i]) :
        y = .hub i ∨ ∃ p c, y = .arm i p c := by
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_nil_iff,
        or_false] at hy
      rcases hy with ⟨p, _, h | h | h⟩ | h
      · exact .inr ⟨p, _, h⟩
      · exact .inr ⟨p, _, h⟩
      · exact .inr ⟨p, _, h⟩
      · exact .inl h
    rcases own a x hx with rfl | ⟨p, c, rfl⟩ <;> rcases own b _ hy with h | ⟨q, d, h⟩ <;>
      injection h <;> omega

variable (Q) in
theorem faithful : Faithful (A := qA Q) (J := qJ Q) (fbQ Q) (fwQ Q) (fjQ Q) where
  output := by
    rintro (x | w | v)
    · simp only [flatV, FV.output, Vertex.output, flatB_aux, flatB_hue]
    · rfl
    · simp only [flatV, FV.output, Vertex.output, fjQ_col]
  adj := by
    rintro (x | w | v) (y | u | v')
    · exact (flatB_edge _ _ _ x y).symm
    · exact (flatB_sees _ _ _ x u).symm
    · exact Iff.rfl
    · exact (flatB_sees _ _ _ y w).symm
    · exact ⟨fun h e => h (congrArg _ e), fun h e => h (flatW_inj _ _ _ _ e)⟩
    · show (fjQ Q v').col ≠ none ↔ _
      rw [fjQ_col]; rfl
    · exact Iff.rfl
    · show (fjQ Q v).col ≠ none ↔ _
      rw [fjQ_col]; rfl
    · rcases v with ⟨i, p, c⟩ | i <;> rcases v' with ⟨j, q, d⟩ | j
      · show (itemIdx Q i = itemIdx Q j ∧ p.val = q.val ∧ c.touch d) ↔
          (i = j ∧ p.val = q.val ∧ c.touch d)
        exact ⟨fun ⟨h1, h2⟩ => ⟨itemIdx_inj h1, h2⟩, fun ⟨h1, h2⟩ => ⟨congrArg _ h1, h2⟩⟩
      · show (itemIdx Q j = itemIdx Q i ∧ c = .center) ↔ (j = i ∧ c = .center)
        exact ⟨fun ⟨h1, h2⟩ => ⟨itemIdx_inj h1, h2⟩, fun ⟨h1, h2⟩ => ⟨congrArg _ h1, h2⟩⟩
      · show (itemIdx Q i = itemIdx Q j ∧ d = .center) ↔ (i = j ∧ d = .center)
        exact ⟨fun ⟨h1, h2⟩ => ⟨itemIdx_inj h1, h2⟩, fun ⟨h1, h2⟩ => ⟨congrArg _ h1, h2⟩⟩
      · exact Iff.rfl
  inj := by
    rintro (x | w | v) (y | u | v') h <;> simp only [flatV, FV.body.injEq, FV.wall.injEq,
      FV.job.injEq, reduceCtorEq] at h
    · rw [flatB_inj _ _ _ _ _ h]
    · rw [flatW_inj _ _ _ _ h]
    · rw [fjQ_inj h]

variable (Q) in
/-- The flat names enumerate the ordinary graph. -/
def enum : Enum (baseQ Q) badj (qGraph Q) where
  f := flatBase (fbQ Q) (fwQ Q) (fjQ Q)
  inj := (faithful Q).base_inj
  mem := mem_baseList (mem_vertList (mem_bodies _ _ _) (mem_walls _ _) mem_jobs)
  nodup := nodup_baseList 228 (nodup_vertList (nodup_bodies _ _ _) (nodup_walls _ _) nodup_jobs)
  adj x y := ((faithful Q).base_adj x y).symm

end Lax334601Proofs.CW7.Flat
