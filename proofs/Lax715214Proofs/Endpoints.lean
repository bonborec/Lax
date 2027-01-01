import Lax715214Proofs.Forgetting

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}

/-- Leaf and root tests. At the root all attachments are empty. -/
def Base (E L : Edges) (V X : Vertices) (P : Family) (f : Frame) :=
  X.card = 1 ∧ Inside E L V X X (restrict P X) f

def Root (f : Frame) :=
  f.away = ∅ ∧ (∀ K ∈ f.addr, f.outside K = ∅) ∧
  ∀ K ∈ f.keys, f.room K + (f.keys.filter (fun D => K ≠ D ∧ Both (f.matrix K D))).card ≤ 2

def Done (f : Frame) := f.dust = ∅ ∧ f.keys.card ≤ 4

theorem Parts.at_root (p : Parts V Q) (t : T ∈ Q) :
    T ∩ V = T ∧ T \ V = ∅ :=
  ⟨inter_eq_left.mpr (p.sub t),sdiff_eq_empty_iff_subset.mpr (p.sub t)⟩

@[simp] theorem hidden_same (P : Family) (X : Vertices) : hidden P X X = ∅ := by
  ext T
  simp only [notMem_empty,iff_false]
  exact fun h => hidden_not_near h (mem_far.mp h).1

@[simp] theorem redSet_empty (E : Edges) (T : Vertices) : redSet E ∅ T = ∅ := by
  simp [redSet]

theorem Base.real (p : Parts V P) (xv : X ⊆ V) (b : Base E L V X P f) :
    Real E L V X X (restrict P X) f := by
  refine ⟨p.project xv,b.2,fun Q _ _ _ _ => ?_⟩
  exact ⟨by simp,by simp,by simp⟩

theorem root_count (p : Parts V Q) (v : View E L V V A Q f) (t : T ∈ near Q A) :
    (f.keys.filter (fun D => T ∩ A ≠ D ∧ Both (f.matrix (T ∩ A) D))).card =
      (redSet E (near Q A) T).card := by
  rw [card_keys p v.keys]
  congr 1
  ext U
  simp only [mem_filter,mem_redSet]
  apply and_congr_right
  intro u
  rw [ne_eq,p.key_inj t u,v.rect _ (addr_key v.keys t) _ (addr_key v.keys u),
    p.piece_key t,p.piece_key u,(p.at_root (mem_near.mp t).1).1,
    (p.at_root (mem_near.mp u).1).1,ne_comm,Red]

theorem root_count_sum (p : Parts V Q) (E : Edges) (ax : A ⊆ V) (T : Vertices) :
    (redSet E Q T).card = (redSet E (hidden Q V A) T).card + (redSet E (near Q A) T).card := by
  simpa only [p.near_all] using count_visible E Q V A T ax

theorem Root.outside (h : Root f) (p : Parts V Q) (eq : f.keys = restrict Q A) (E : Edges) :
    Outside E V V Q f := by
  refine ⟨fun K k => ?_,by rw [p.far_empty,h.1];simp [flat]⟩
  rw [h.2.1 _ k,sdiff_eq_empty_iff_subset.mpr (piece_sub p eq k),mask_empty]

theorem Root.width (r : Root f) (u : Real E L V V A P f) (av : A ⊆ V) : Width E P := by
  have p := u.parts
  have w := (inside_self p av).mpr u.inside
  have b := u.sound P p p.restrict_self (p.marked av) (r.outside p w.keys E)
  intro T t
  rcases near_or_hidden (p.near_all.symm ▸ t : T ∈ near P V) A with a|h
  · have l := r.2.2 _ (w.keys.symm ▸ near_key a)
    rw [root_count p w a] at l
    rw [root_count_sum p E av T]
    exact (Nat.add_le_add_right (b.room _ a) _).trans l
  simpa only [p.near_all] using b.degree _ h

theorem record_root {c : Vertices → ℕ} (p : Parts V Q) (ax : A ⊆ V) (L : Edges)
    (a : Credit E Q V A c) : Root (record E L V V A Q c) := by
  have v := record_view E L V V A Q c
  have o := record_outside E L V V A Q c
  refine ⟨by rw [o.away,p.far_empty];simp [flat],fun K k => ?_,fun K k => ?_⟩
  · rw [o.outer K k,sdiff_eq_empty_iff_subset.mpr (piece_sub p v.keys k),mask_empty]
  obtain ⟨T,t,rfl⟩ := key_near (show K ∈ restrict Q A from k)
  rw [root_count p v t,record_room _ _ _ _ _ (addr_of_key k)]
  have l := a.high T t
  rw [root_count_sum p E ax T] at l
  omega

theorem Done.endpoints (d : Done f) (u : Real E L V V A P f) :
    far P A = ∅ ∧ P.card ≤ 4 := by
  have eq := d.1
  rw [u.inside.dust] at eq
  have e : far P A = ∅ := by
    ext T
    simp only [notMem_empty,iff_false]
    intro t
    obtain ⟨x,hx⟩ := u.parts.ne (mem_far.mp t).1
    have := mask_sub E (V \ V) (flat_sub u.parts (far_subset P A)) (mem_flat.mpr ⟨T,t,hx⟩)
    rw [eq] at this
    exact notMem_empty _ this
  have l := d.2
  rw [u.inside.keys] at l
  have s := u.parts.card_far A
  rw [e,card_empty] at s
  exact ⟨e,by omega⟩

theorem record_done (V : Vertices) (l : Q.card ≤ 4) (m : hidden Q V A = ∅)
    (E L : Edges) (c : Vertices → ℕ) : Done (record E L V V A Q c) := by
  refine ⟨?_,(restrict_card_le Q A).trans l⟩
  rw [(record_view E L V V A Q c).dust,m];simp [flat]

end
end Lax715214Proofs
