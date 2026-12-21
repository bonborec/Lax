import Lax334601Proofs.Middle
import Lax334601Proofs.Close

namespace Lax334601Proofs.Upper
open Lax334601.ThreePartition Body Role Vertex Reduction Atom Build Chain
open Scene
open Shade
variable {A : Instance} {o : Order A} {a b : Piece A} {i j k r c : ℕ} {x y : Name}
attribute [local irreducible] Reduction.output
variable {g : Role} {v : Clock} {z z' : Shade}

theorem closeParity (he : i+1 = slots A) : (i+1)%2 = 0 := by
  rw [he,slots]
  omega

theorem tokenTarget {t} (hg : g ∈ closeRead A i (token t)) : g ∈ Role.h :: S (i+1) := by
  simp only [closeRead] at hg
  split at hg
  · rename_i he
    simp [S,closeParity he,List.mem_singleton.mp hg]
  · simp [List.mem_singleton.mp hg]

theorem closeBase (hi : i < slots A) (hy : AtY o c i y (base g)) (hg : g ∈ Role.h :: S (i+1)) :
    AtX o c i y (base g) := by
  cases hy with
  | prior p hp => exact .prior _ hp
  | clk r v le hv free old =>
    have hu := (early_roles (by omega : r < 2*slots A) hv)
    have hvu : v = .u := by
      apply hu.2.1.mp
      unfold S at hg
      split at hg <;> simpa [hu.1] using hg
    have ne : r ≠ 2*i+1 := fun eq => old eq hvu
    exact .clk r v (by omega) hv free
  | itm b u hu le => exact (item_item hu (i+1) c1 hg).elim

theorem toToken (hi : i < slots A) (hy : AtY o c i y (base g)) (hg : g ∈ Role.h :: S (i+1))
    (t : Bool) : (world A).edge (bv c (W i t)) y := by
  exact token_base hi t (closeBase hi hy hg) hg

theorem toDemand (hi : i < slots A) (hy : AtY o c i y (base g)) (hg : g ∈ Role.h :: S (i+1))
    (hb : atPos o b = i+1) (t : Bool) : (world A).edge (bv c (D b t)) y := by
  have he : S b.k = S (i+1) := by simp [S,parity hb]
  cases hy with
  | prior p hp =>
    rw [seed_edge hp,readD]
    simpa only [he] using hg
  | clk r v le hv =>
    rw [same,D,Z,old_mixed (by omega) hv]
    change (clockSig A r v).1 ∈ (sig A (D b t)).2
    rw [readD]
    simpa only [he] using hg
  | itm b u hu => exact (item_item hu (i+1) c1 hg).elim

theorem toReader (hx : AtY o c i x (base g)) (hg : demand g) :
    (world A).edge x (bv c (U i)) := by
  apply (world A).symm
  have mem : g ∈ [f1,c1,c2] := by simp [demand] at hg; simp [hg]
  cases hx with
  | prior p hp => rw [seed_edge hp]; exact mem
  | clk r v le hv free old =>
    rw [same]
    rcases le.eq_or_lt with rfl|lt
    · simp [U,edge,Ne.symm (old rfl)]
    · exact (readU_clock (by omega) free).mpr mem
  | itm b u =>
    rw [same]
    exact Or.inl ⟨rfl,hg⟩

theorem tokenJoin {t : Bool} (hr : closeJoin A i (token t) z) :
    ∃ g, z = base g ∧ g ∈ closeRead A i (token t) := by
  cases z with
  | base g => exact ⟨g,rfl,hr⟩
  | token s =>
    simp only [closeJoin,closeRead,C] at hr
    split_ifs at hr <;> simp at hr
  | _ => simp [closeJoin] at hr

theorem baseJoin (hr : closeJoin A i (base g) z) :
    z = reader ∧ demand g := by
  cases z <;> simp [closeJoin,closeRead] at hr ⊢
  exact hr

theorem readerJoin (A : Instance) (i) (z : Shade) : ¬closeJoin A i reader z := by
  cases z <;> simp [closeJoin,closeRead]

theorem pathJoin (hd : ¬width A ∣ i+1) (z : Shade) : ¬closeJoin A i path z := by
  cases z <;> simp [closeJoin,closeRead,hd]

theorem oldEnd (hi : i < slots A) (hx : AtY o c i x z) (hy : AtY o c i y z')
    (rel : closeJoin A i z z') : (world A).edge x y := by
  by_cases hb : ∃ g, z = base g
  · obtain ⟨g,rfl⟩ := hb
    obtain ⟨rfl,hg⟩ := baseJoin rel
    cases hy
    exact toReader hx hg
  cases hx with
  | prior | clk | itm => exact (hb ⟨_,rfl⟩).elim
  | tok t =>
    obtain ⟨g,rfl,hg⟩ := tokenJoin rel
    exact toToken hi hy (tokenTarget hg) t
  | dem b h t =>
    obtain ⟨g,rfl,hg⟩ := tokenJoin rel
    exact toDemand hi hy (tokenTarget hg) h t
  | current => exact (readerJoin A _ _ rel).elim
  | tip b h hl => exact (pathJoin (cut_live h hl) _ rel).elim

theorem noReader (hv : v ∈ clockGroup A (2*(i+1))) : closeShade v ≠ reader := by
  rcases closeCases hv with ⟨g,_,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨⟨t,rfl⟩,_⟩|⟨rfl|rfl|rfl,_⟩|⟨rfl,_⟩ <;>
    simp [closeShade]

theorem newTarget (hv : v ∈ clockGroup A (2*(i+1))) (t : Bool) :
    ¬closeJoin A i (token t) (closeShade v) := by
  intro rel
  obtain ⟨g,eq,hg⟩ := tokenJoin rel
  rcases closeCases hv with ⟨u,hu,rfl⟩|⟨b,rfl⟩|⟨b,rfl⟩|⟨⟨b,rfl⟩,_⟩|⟨rfl|rfl|rfl,he⟩|⟨rfl,_⟩ <;>
    simp [closeShade] at eq <;> cases eq
  · exact item_guard hu (i+1) c1 (tokenTarget hg)
  · exact item_item (g := C b) (by cases b <;> decide) (i+1) c1 (tokenTarget hg)
  · simp [closeRead,he] at hg

theorem reverseEnd (hx : AtY o c i x z) (hy : Close A c i y z')
    (rel : closeJoin A i z z') : (world A).edge x y := by
  obtain ⟨v,hv,rfl,rfl⟩ := hy
  cases hx with
  | prior | clk | itm => exact (noReader hv (baseJoin rel).1).elim
  | tok | dem => exact (newTarget hv _ rel).elim
  | current => exact (readerJoin A _ _ rel).elim
  | tip b h hl => exact (pathJoin (cut_live h hl) _ rel).elim

theorem newEnd (hx : Close A c i x z) (hy : Close A c i y z')
    (rel : closeJoin A i z z') : (world A).edge x y := by
  obtain ⟨v,hv,rfl,rfl⟩ := hx
  obtain ⟨w,hw,rfl,rfl⟩ := hy
  rw [same]
  simp only [edge,if_true]
  rintro rfl
  cases v <;> simp [closeShade,closeJoin,closeRead] at rel
  all_goals unfold C at rel; split_ifs at rel <;> simp at rel

theorem closingStep (hi : i < slots A) :
    Step A (AtY o c i) (Close A c i) (AtX o c (i+1)) (closeJoin A i) (closeRelease A i) where
  cross := closeCross
  oo := oldEnd hi
  nn := newEnd
  on' := reverseEnd
  old := oldCloseRelease hi
  new := newCloseRelease hi

theorem closing (hi : i < slots A) (h : Made A (doneY o c i) (AtY o c i)) :
    Made A (doneX o c (i+1)) (AtX o c (i+1)) := by
  refine h.next (clockSmall A c (2*(i+1))) ?_ ?_ closeUnion (closingStep hi)
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,v,hv,rfl,rfl⟩
  · intro x hx hy
    rw [show 2*(i+1) = 2*i+1+1 by omega] at hy
    exact clockDisj x hx hy

theorem lastBase (h : AtX o c (slots A) x z) : z = basic A x := by
  cases h with
  | prior | clk | itm => rfl
  | tok _ hi => exact (Nat.lt_irrefl _ hi).elim
  | tip b hb hl =>
    exact (ne_of_lt hl (o.cut b (show width A ∣ atPos o b by rw [hb]; exact last_cut A))).elim

def withBody (A : Instance) (c : ℕ) (x : Name) :=
  seed A c x ∨ ∃ v ∈ vertices A, x = bv c v

theorem lastBody (x : Name) : doneX o c (slots A) x ↔ withBody A c x := by
  constructor
  · rintro (hs|⟨j,le,v,hv,rfl⟩|⟨b,_,g,hg,rfl⟩)
    · exact .inl hs
    · exact .inr ⟨_,mem_clock.mpr ⟨le,hv⟩,rfl⟩
    · exact .inr ⟨_,zmem b hg,rfl⟩
  · rintro (hs|⟨v,hv,rfl⟩)
    · exact .inl hs
    cases v with
    | clock r v =>
      obtain ⟨le,hv⟩ := mem_clock.mp hv
      exact .inr (.inl ⟨_,le,v,hv,rfl⟩)
    | item j k g =>
      obtain ⟨hj,hk,le,hg⟩ := mem_item.mp hv
      let b : Piece A := ⟨j,k,hj,hk,le⟩
      exact .inr (.inr ⟨b,(pos_bounds o b).2,g,hg,rfl⟩)

end Lax334601Proofs.Upper
