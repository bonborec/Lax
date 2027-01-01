import Lax715214Proofs.DropOutside

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}

/-- Read a rectangle, including the attachment on the first side.
The second side is being hidden and is entirely inside. -/
def fires (E : Edges) (f : Frame) (K D : Vertices) : Prop :=
  K ≠ D ∧ Both (f.matrix K D ∪ color E (f.outside K) (f.inside D))

def Pay (E : Edges) (B : Vertices) (f g : Frame) :=
  (∀ K ∈ near f.keys B,
    f.room K + ((far f.keys B).filter (fires E f K)).card ≤ g.room (K ∩ B)) ∧
  ∀ D ∈ far f.keys B, f.room D + (f.keys.filter (fun K => fires E f K D)).card ≤ 2

def Settle (E : Edges) (Q : Family) (A B : Vertices) (f g : Frame) :=
  (∀ T ∈ near Q B, f.room (T ∩ A) + (redSet E (hidden Q A B) T).card ≤ g.room (T ∩ B)) ∧
  ∀ U ∈ hidden Q A B, f.room (U ∩ A) + (redSet E (near Q A) U).card ≤ 2

theorem inter_and_rest (T X : Vertices) : T ∩ X ∪ (T \ X) = T := by
  ext; simp only [mem_union,mem_inter,mem_sdiff];tauto

theorem read_fire (p : Parts V Q) (m : Marked Q X B) (ax : A ⊆ X) (ba : B ⊆ A)
    (v : View E L V X A Q f) (o : Outside E V X Q f)
    (t : T ∈ near Q A) (u : U ∈ hidden Q A B) :
    fires E f (T ∩ A) (U ∩ A) ↔ T ≠ U ∧ Red E T U := by
  have a := (mem_far.mp u).1
  have k := addr_key v.keys t
  have l := addr_key v.keys a
  have ux := m.pure (drop_sub ax ba u)
  have tx : T \ X ⊆ V \ X := sdiff_subset_sdiff (p.sub (mem_near.mp t).1) Subset.rfl
  rw [fires,ne_eq,p.key_inj t a,v.rect _ k _ l,o.outer _ k,v.core _ l,p.piece_key t,
    p.piece_key a,inter_eq_left.mpr ux,color_masks E tx ux Subset.rfl Subset.rfl,
    ← color_union,inter_and_rest,Red]

theorem card_keys (p : Parts V Q) (v : R = restrict Q A)
    (r : Vertices → Prop) [DecidablePred r] :
    (R.filter r).card = ((near Q A).filter (fun T => r (T ∩ A))).card := by
  let F := (near Q A).filter fun T => r (T ∩ A)
  have e : R.filter r = F.image (· ∩ A) := by
    ext K
    rw [mem_image,mem_filter,v]
    constructor
    · rintro ⟨k,h⟩
      obtain ⟨T,t,rfl⟩ := key_near k
      exact ⟨T,mem_filter.mpr ⟨t,h⟩,rfl⟩
    · rintro ⟨T,t,rfl⟩
      obtain ⟨u,h⟩ := mem_filter.mp t
      exact ⟨near_key u,h⟩
  rw [e]
  exact card_image_of_injOn (fun _ z _ k => (p.key_inj (mem_filter.mp z).1 (mem_filter.mp k).1).mp)

theorem card_fires (p : Parts V Q) (m : Marked Q X B) (ax : A ⊆ X) (ba : B ⊆ A)
    (v : View E L V X A Q f) (o : Outside E V X Q f) (t : T ∈ near Q A) :
    ((far f.keys B).filter (fires E f (T ∩ A))).card = (redSet E (hidden Q A B) T).card := by
  rw [far,filter_filter,card_keys p v.keys]
  congr 1
  ext U
  simp only [mem_filter,mem_redSet]
  constructor
  · rintro ⟨u,d,e⟩
    have z : U ∈ hidden Q A B := mem_far.mpr ⟨u,disjoint_left.mpr
      fun _ hu b => disjoint_left.mp d (mem_inter.mpr ⟨hu,ba b⟩) b⟩
    obtain ⟨n,r⟩ := (read_fire p m ax ba v o t z).mp e
    exact ⟨z,n.symm,r⟩
  rintro ⟨z,n,r⟩
  obtain ⟨u,d⟩ := mem_far.mp z
  exact ⟨u,d.mono_left inter_subset_left,(read_fire p m ax ba v o t z).mpr ⟨n.symm,r⟩⟩

theorem card_fired (p : Parts V Q) (m : Marked Q X B) (ax : A ⊆ X) (ba : B ⊆ A)
    (v : View E L V X A Q f) (o : Outside E V X Q f) (u : U ∈ hidden Q A B) :
    (f.keys.filter (fun K => fires E f K (U ∩ A))).card = (redSet E (near Q A) U).card := by
  rw [card_keys p v.keys]
  congr 1
  ext T
  simp only [mem_filter,mem_redSet]
  exact and_congr_right fun t => (read_fire p m ax ba v o t u).trans
    (and_congr_right fun _ => red_comm)

theorem pay_iff (p : Parts V Q) (m : Marked Q X B) (ax : A ⊆ X) (ba : B ⊆ A)
    (v : View E L V X A Q f) (o : Outside E V X Q f) :
    Pay E B f g ↔ Settle E Q A B f g := by
  constructor
  · rintro ⟨a,b⟩
    constructor
    · intro T t
      have n := near_mono Q ba t
      have z := a _ (show T ∩ A ∈ near f.keys B from mem_near.mpr
        ⟨v.keys.symm ▸ near_key n,by rw [key_inter _ ba];exact (mem_near.mp t).2⟩)
      rwa [key_inter _ ba,card_fires p m ax ba v o n] at z
    intro U u
    have z := b _ (dropped_key v.keys u)
    rwa [card_fired p m ax ba v o u] at z
  rintro ⟨a,b⟩
  constructor
  · intro K k
    obtain ⟨r,l⟩ := mem_near.mp k
    obtain ⟨T,t,rfl⟩ := key_near (v.keys ▸ r : K ∈ restrict Q A)
    rw [key_inter _ ba] at l ⊢
    rw [card_fires p m ax ba v o t]
    exact a T (mem_near.mpr ⟨(mem_near.mp t).1,l⟩)
  intro K k
  have u := key_dropped p v.keys ba k
  have e := (p.key_piece (v.keys ▸ (mem_far.mp k).1 : K ∈ restrict Q A)).2
  have z := b _ u
  rwa [← card_fired p m ax ba v o u,e] at z

end
end Lax715214Proofs
