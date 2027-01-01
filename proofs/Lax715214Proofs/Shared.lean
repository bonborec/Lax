import Lax715214Proofs.Enclosed

/-! Follow a family of branch edges backwards until one end has no
other red neighbor. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

def Shared (E : Edges) (P L : Family) (X Y : Vertices) :=
  X ∈ P ∧ Y ∈ P ∧ X ≠ Y ∧ ∀ D ∈ L, Across E D X Y

variable {E : Edges} {V W X Y Z U A B M D T : Vertices} {P Q L : Family}
    {H : History E V} {i : ℕ}

theorem Shared.symm (h : Shared E P L X Y) : Shared E P L Y X :=
  ⟨h.2.1,h.1,h.2.2.1.symm,fun D a => (h.2.2.2 D a).symm⟩

theorem Shared.broad (h : Shared E P L X Y) (sep : Separated W P)
    (l : L ⊆ comps E W) (k : 1 < L.card) : Broad E W X := by
  obtain ⟨D,d,T,t,n⟩ := one_lt_card.mp k
  have a := (h.2.2.2 D d).left
  obtain ⟨x,m⟩ := a
  exact broad_of_two (l d) (l t) n
    (sep h.1 (mem_inter.mp m).2 ((comps_parts _ _).sub (l d) (mem_inter.mp m).1))
    (h.2.2.2 D d).left (h.2.2.2 T t).left

theorem Shared.red (h : Shared E P L X Y) (sep : Separated W P)
    (l : L ⊆ comps E W) (k : 1 < L.card) : Y ∈ redSet E P X := by
  obtain ⟨D,d,_,_,_⟩ := one_lt_card.mp k
  exact mem_redSet.mpr ⟨h.2.1,h.2.2.1.symm,(h.broad sep l k).red
    (h.symm.broad sep l k).1 (h.2.2.2 D d).link⟩

theorem Shared.split (p : Parts V P) (w : Width E P)
    (a : A ∈ P) (b : B ∈ P) (ab : A ≠ B) (y : Y ∈ P)
    (h : Shared E (merge P A B) L (A ∪ B) Y) (sep : Separated W (merge P A B))
    (l : L ⊆ comps E W) (k : 1 < L.card) (busy : ¬ Only E (merge P A B) Y (A ∪ B)) :
    ∃ U Z, Shared E P L U Z := by
  unfold Only at busy
  push Not at busy
  obtain ⟨Z,z,ne⟩ := busy
  obtain ⟨g,n,r⟩ := mem_redSet.mp z
  obtain ⟨z',za,zb⟩ := (mem_merge.mp g).resolve_left ne
  have rz := mem_redSet.mpr ⟨z',n,r⟩
  have dis := (p.merge a b).disj h.1 h.2.1 h.2.2.1
  have aux {U} (m : U ∈ P) (s : U ⊆ A ∪ B) : U ≠ Y := by
    obtain ⟨_,u⟩ := p.ne m
    exact fun e => disjoint_left.mp dis (s u) (e ▸ u)
  have ay := aux a subset_union_left
  have by' := aux b subset_union_right
  by_cases ea : Link E A Y
  · have sub := (h.broad sep l k).1
    have br := h.symm.broad sep l k
    have ra := mem_redSet.mpr ⟨a,ay,br.red (subset_union_left.trans sub) ea.symm⟩
    refine ⟨A,Y,a,y,ay,fun D d => (h.2.2.2 D d).split.resolve_right ?_⟩
    intro eb
    have rb := mem_redSet.mpr ⟨b,by',br.red (subset_union_right.trans sub) eb.symm.link⟩
    rcases w.two y rz ra za rb with e|e
    · exact zb e.symm
    exact ab e.symm
  exact ⟨B,Y,b,y,by',fun D d => (h.2.2.2 D d).split.resolve_left fun m => ea m.link⟩

theorem Shared.back (p : Parts V P) (w : Width E P) (j : Move P Q)
    (h : Shared E Q L X Y) (sep : Separated W Q)
    (l : L ⊆ comps E W) (k : 1 < L.card)
    (u : ¬ Only E Q X Y) (v : ¬ Only E Q Y X) : ∃ U Z, Shared E P L U Z := by
  rcases j with rfl|⟨A,a,B,b,ab,rfl⟩
  · exact ⟨_,_,h⟩
  rcases mem_merge.mp h.1 with rfl|⟨x,_⟩
  · have y := ((mem_merge.mp h.2.1).resolve_left h.2.2.1.symm).1
    exact h.split p w a b ab y sep l k v
  rcases mem_merge.mp h.2.1 with rfl|⟨y,_⟩
  · exact h.symm.split p w a b ab x sep l k u
  exact ⟨_,_,x,y,h.2.2⟩

theorem shared_spare (H : History E V) (sep : Separated W (H.part i))
    (l : L ⊆ comps E W) (k : 1 < L.card) (h : Shared E (H.part i) L X Y) :
    ∃ j ≤ i, ∃ U Z, Shared E (H.part j) L U Z ∧ Only E (H.part j) Z U := by
  induction i generalizing X Y with
  | zero => exact ((h.broad sep l k).not_single (H.init ▸ h.1)).elim
  | succ i ih =>
    by_cases v : Only E (H.part (i+1)) Y X
    · exact ⟨_,le_rfl,_,_,h,v⟩
    by_cases u : Only E (H.part (i+1)) X Y
    · exact ⟨_,le_rfl,_,_,h.symm,u⟩
    obtain ⟨_,_,m⟩ := h.back (H.parts i) (H.width i) (H.move i) sep l k u v
    obtain ⟨j,r,s⟩ := ih (sep.earlier (H.refines (Nat.le_succ i))) m
    exact ⟨j,Nat.le_succ_of_le r,s⟩

end
end Lax715214Proofs
