import Lax334601Proofs.Flat.Board

/-!
Lists of all flat body and wall vertices of a shape. Each list has no duplicates and
contains exactly the flat names of the board.
-/

namespace Lax334601Proofs.CW7.Flat

set_option autoImplicit false

open Shape

def FKind.all : List FKind := [.x false, .x true, .d false, .d true, .z, .e]

def leafKinds : List Leaf.Node :=
  [.pole false false, .pole false true, .pole true false, .pole true true, .peg false, .peg true]

theorem FKind.mem_all (k : FKind) : k ∈ FKind.all := by
  rcases k with (_ | _) | (_ | _) | _ | _ <;> simp [all]

theorem mem_leafKinds (k : Leaf.Node) : k ∈ leafKinds := by
  rcases k with ⟨_ | _, _ | _⟩ | (_ | _) <;> simp [leafKinds]

theorem FKind.nodup_all : FKind.all.Nodup := by
  simp [all]

theorem nodup_leafKinds : leafKinds.Nodup := by
  simp [leafKinds]

/-- The local vertices of a fork. -/
def locals (p : ℕ × ℕ) (a b c : ℕ) : List FB := FKind.all.map (.fnode p a b c)

/-- The vertices of a leaf. -/
def leafs (p : ℕ × ℕ) (q : ℕ) : List FB := leafKinds.map (.lnode p q)

/-- All flat body vertices, a fork before its children. -/
def bodies : Shape → ℕ × ℕ → ℕ → List FB
  | .leaf, p, o => leafs p o
  | .fork l r, p, o => locals p o (o + l.cap) (o + l.cap + r.cap) ++
      (bodies l (o, o + l.cap + r.cap) o ++ bodies r (o, o + l.cap + r.cap) (o + l.cap))

/-- All flat wall vertices. -/
def walls : Shape → ℕ → List FW
  | .leaf, o => [⟨o, false⟩, ⟨o, true⟩]
  | .fork l r, o => walls l o ++ walls r (o + l.cap)

theorem mem_locals {p : ℕ × ℕ} {a b c : ℕ} {x : FB} :
    x ∈ locals p a b c ↔ ∃ k, x = .fnode p a b c k := by
  simp only [locals, List.mem_map]
  exact ⟨fun ⟨k, _, h⟩ => ⟨k, h.symm⟩, fun ⟨k, h⟩ => ⟨k, FKind.mem_all k, h.symm⟩⟩

theorem mem_leafs {p : ℕ × ℕ} {q : ℕ} {x : FB} : x ∈ leafs p q ↔ ∃ k, x = .lnode p q k := by
  simp only [leafs, List.mem_map]
  exact ⟨fun ⟨k, _, h⟩ => ⟨k, h.symm⟩, fun ⟨k, h⟩ => ⟨k, mem_leafKinds k, h.symm⟩⟩

theorem mem_bodies : ∀ (t : Shape) (p : ℕ × ℕ) (o : ℕ) (x : FB),
    x ∈ bodies t p o ↔ ∃ v, flatB t p o v = x
  | .leaf, p, o, x => by
      rw [bodies, mem_leafs]
      exact ⟨fun ⟨k, h⟩ => ⟨k, h.symm⟩, fun ⟨k, h⟩ => ⟨k, h.symm⟩⟩
  | .fork l r, p, o, x => by
      rw [bodies, List.mem_append, List.mem_append, mem_locals, mem_bodies l, mem_bodies r]
      constructor
      · rintro (⟨k, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩)
        · rcases k with i | i | _ | _
          · exact ⟨.x i, rfl⟩
          · exact ⟨.d i, rfl⟩
          · exact ⟨.z, rfl⟩
          · exact ⟨.e, rfl⟩
        · exact ⟨.old false v, rfl⟩
        · exact ⟨.old true v, rfl⟩
      · rintro ⟨v, rfl⟩
        rcases v with ⟨_ | _, v⟩ | i | i | _ | _
        · exact .inr (.inl ⟨v, rfl⟩)
        · exact .inr (.inr ⟨v, rfl⟩)
        · exact .inl ⟨.x i, rfl⟩
        · exact .inl ⟨.d i, rfl⟩
        · exact .inl ⟨.z, rfl⟩
        · exact .inl ⟨.e, rfl⟩

theorem bodies_range {t : Shape} {p : ℕ × ℕ} {o : ℕ} {x : FB} (h : x ∈ bodies t p o) :
    o ≤ x.lo ∧ x.lo < x.hi ∧ x.hi ≤ o + t.cap := by
  obtain ⟨v, rfl⟩ := (mem_bodies t p o x).mp h
  exact flatB_range t p o v

theorem nodup_locals (p : ℕ × ℕ) (a b c : ℕ) : (locals p a b c).Nodup :=
  FKind.nodup_all.map (fun _ _ h => by injection h)

theorem nodup_leafs (p : ℕ × ℕ) (q : ℕ) : (leafs p q).Nodup :=
  nodup_leafKinds.map (fun _ _ h => by injection h)

theorem nodup_bodies : ∀ (t : Shape) (p : ℕ × ℕ) (o : ℕ), (bodies t p o).Nodup
  | .leaf, p, o => nodup_leafs p o
  | .fork l r, p, o => by
      have hl := l.positive
      have hr := r.positive
      rw [bodies, List.nodup_append, List.nodup_append]
      refine ⟨nodup_locals _ _ _ _, ⟨nodup_bodies l _ _, nodup_bodies r _ _, ?_⟩, ?_⟩
      · intro x hx y hy e
        subst e
        have := bodies_range hx
        have := bodies_range hy
        omega
      · intro x hx y hy e
        subst e
        obtain ⟨k, rfl⟩ := mem_locals.mp hx
        rcases List.mem_append.mp hy with hy | hy
        · have := bodies_range hy
          simp only [FB.hi] at this
          omega
        · have := bodies_range hy
          simp only [FB.lo] at this
          omega

theorem mem_walls : ∀ (t : Shape) (o : ℕ) (x : FW), x ∈ walls t o ↔ ∃ w, flatW t o w = x
  | .leaf, o, x => by
      simp only [walls, List.mem_cons, List.mem_nil_iff, or_false]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
      · rintro ⟨(_ | _), rfl⟩
        · exact .inl rfl
        · exact .inr rfl
  | .fork l r, o, x => by
      rw [walls, List.mem_append, mem_walls l, mem_walls r]
      constructor
      · rintro (⟨w, rfl⟩ | ⟨w, rfl⟩)
        · exact ⟨⟨false, w⟩, rfl⟩
        · exact ⟨⟨true, w⟩, rfl⟩
      · rintro ⟨⟨_ | _, w⟩, rfl⟩
        · exact .inl ⟨w, rfl⟩
        · exact .inr ⟨w, rfl⟩

/-- The walls in order of their leaves. -/
def wallRange (o n : ℕ) : List FW :=
  (List.range n).flatMap fun q => [⟨o + q, false⟩, ⟨o + q, true⟩]

theorem walls_eq : ∀ (t : Shape) (o : ℕ), walls t o = wallRange o t.cap
  | .leaf, o => by simp [walls, wallRange, cap]
  | .fork l r, o => by
      rw [walls, walls_eq l, walls_eq r, wallRange, wallRange, wallRange, cap, List.range_add,
        List.flatMap_append, List.flatMap_map]
      congr 1
      apply List.flatMap_congr
      intro q _
      rw [Nat.add_assoc]

theorem nodup_wallRange (o n : ℕ) : (wallRange o n).Nodup := by
  rw [wallRange, List.nodup_flatMap]
  refine ⟨fun q _ => by simp, ?_⟩
  refine (List.nodup_range).pairwise_of_forall_ne ?_
  intro a _ b _ ne x hx hy
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with h | h <;> injection h <;> omega

theorem nodup_walls (t : Shape) (o : ℕ) : (walls t o).Nodup := by
  rw [walls_eq]; exact nodup_wallRange o t.cap

end Lax334601Proofs.CW7.Flat
