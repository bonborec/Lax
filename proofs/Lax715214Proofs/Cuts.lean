import Lax715214Proofs.Families
import Lax715214Proofs.Numbering
import Lax528502.Fringes

namespace Lax715214Proofs
open Finset Classical Lax528502
noncomputable section

/-- All crossing edges have an endpoint in W. -/
def Shield (E : Edges) (V X W : Vertices) : Prop :=
  ∀ x ∈ V, x ∈ X → ∀ y ∈ V, y ∉ X → Adj E x y → x ∈ W ∨ y ∈ W

def Covered (E : Edges) (V : Vertices) (b : ℕ) (X : Vertices) :=
  X ⊆ V ∧ ∃ W : Vertices, W.card ≤ b ∧ Shield E V X W

variable {E : Edges} {V U X Y W : Vertices} {bags F : Family} {q b d : ℕ}

theorem Shield.out (h : Shield E V X W) : Shield E V (V \ X) W := by
  intro x xv hx y yv hy e
  have yx := by_contra fun ny => hy (mem_sdiff.mpr ⟨yv,ny⟩)
  exact (h _ yv yx _ xv (mem_sdiff.mp hx).2 e.symm).symm

theorem Covered.unions (h : ∀ X ∈ F, Covered E V b X) (le : F.card ≤ d) :
    Covered E V (d*b) (flat F) := by
  refine ⟨fun _ hx => ?_,?_⟩
  · obtain ⟨X,hX,hx⟩ := mem_flat.mp hx
    exact (h X hX).1 hx
  have aux (X) : ∃ W : Vertices, W.card ≤ b ∧ (X ∈ F → Shield E V X W) := by
    by_cases hx : X ∈ F
    · obtain ⟨W,l,k⟩ := (h X hx).2
      exact ⟨W,l,fun _ => k⟩
    exact ⟨∅,by simp,fun e => False.elim (hx e)⟩
  choose S hs cover using aux
  refine ⟨F.biUnion S,(card_biUnion_le_card_mul F S b (fun X _ => hs X)).trans
    (Nat.mul_le_mul_right _ le),?_⟩
  intro x xv hx y yv hy e
  obtain ⟨X,hX,hx⟩ := mem_flat.mp hx
  have ny : y ∉ X := fun k => hy (mem_flat.mpr ⟨_,hX,k⟩)
  exact (cover X hX _ xv hx _ yv ny e).imp
    (fun k => mem_biUnion.mpr ⟨_,hX,k⟩) (fun k => mem_biUnion.mpr ⟨_,hX,k⟩)

theorem chain_bag (hit : Hits E U bags) {X : Finset (↥V)}
    (C : ChainCuts.Cover (graphOn E V) X d) (j : Fin d) :
    ∃ B ∈ bags, ∀ v : ↥V, v.val ∈ U → ∀ u ∈ C.neighbors j v, u.val ∈ U →
      u.val ∈ B ∨ v.val ∈ B := by
  let R := (univ ×ˢ univ : Finset (↥V × ↥V)).filter fun p =>
    p.1.val ∈ U ∧ p.2.val ∈ U ∧ p.1 ∈ C.neighbors j p.2
  let H := R.image fun p => ({p.1.val,p.2.val} : Vertices)
  have rep {D : Vertices} (hd : D ∈ H) : ∃ u v : ↥V, u.val ∈ U ∧ v.val ∈ U ∧
      u ∈ C.neighbors j v ∧ D = {u.val,v.val} := by
    obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_image.mp hd
    exact ⟨u,v,(mem_filter.mp hp).2.1,(mem_filter.mp hp).2.2.1,(mem_filter.mp hp).2.2.2,rfl⟩
  have ok : ∀ D ∈ H, D ⊆ U ∧ Conn E D := by
    intro D hd
    obtain ⟨u,v,hu,hv,e,rfl⟩ := rep hd
    exact ⟨insert_subset hu (singleton_subset_iff.mpr hv),
      (conn_singleton E _).add (mem_singleton_self _) (C.sound j v u e).2.2.symm⟩
  have touch : ∀ D ∈ H, ∀ T ∈ H, Touch E D T := by
    intro D hd T ht
    obtain ⟨u,v,_,_,uv,rfl⟩ := rep hd
    obtain ⟨a,b,_,_,ab,rfl⟩ := rep ht
    rcases C.nested j v b with le|le
    · exact ⟨u.val,by simp,b.val,by simp,.inr (C.sound j b u (le uv)).2.2⟩
    exact ⟨v.val,by simp,a.val,by simp,.inr (C.sound j v a (le ab)).2.2.symm⟩
  obtain ⟨B,hb,meet⟩ := hit H ok touch
  refine ⟨B,hb,fun v hv u e hu => ?_⟩
  have incl : {u.val,v.val} ∈ H :=
    mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨by simp,hu,hv,e⟩,rfl⟩
  obtain ⟨a,ha⟩ := meet _ incl
  obtain ⟨h,h'⟩ := mem_inter.mp ha
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl <;> simp [h']

theorem chain_shield (hit : Hits E U bags) (uv : U ⊆ V) {X : Finset (↥V)}
    (C : ChainCuts.Cover (graphOn E V) X d) :
    ∃ W ∈ choices d bags, Shield E U (X.map (subNumber V)) (flat W) := by
  choose B hb covers using chain_bag hit C
  refine ⟨univ.image B,mem_choices.mpr ⟨image_subset_iff.mpr (fun x _ => hb x),
    card_image_le.trans (by simp)⟩,?_⟩
  intro u hu hx v hv hy e
  let a : ↥V := ⟨u,uv hu⟩
  let b : ↥V := ⟨v,uv hv⟩
  have ax : a ∈ X := (mem_map' (subNumber V)).mp hx
  have bx : b ∉ X := fun k => hy ((mem_map' (subNumber V)).mpr k)
  obtain ⟨j,hj⟩ := C.covers a ax b bx e
  have m := mem_image_of_mem B (mem_univ j)
  exact (covers j b hv a hj hu).imp (fun k => mem_flat.mpr ⟨_,m,k⟩)
    (fun k => mem_flat.mpr ⟨_,m,k⟩)

end
end Lax715214Proofs
