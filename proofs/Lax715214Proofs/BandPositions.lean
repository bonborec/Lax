import Lax715214Proofs.BandPoints
import Lax715214Proofs.BandwidthBudget

namespace Lax715214Proofs.Band

open Finset BandwidthBudget
open scoped Classical

abbrev Cell (N : ℕ) := Fin N
abbrev Rail (N : ℕ) := Cell N × Bool
abbrev Layer (N : ℕ) := Fin (N*4)
abbrev Pos (N : ℕ) := Layer N × Point
abbrev Signal (N : ℕ) := Pos N × Bool
abbrev Var (N : ℕ) := Rail N × Bool
abbrev Triple (N : ℕ) := Var N × Option Bool

variable {N : ℕ}

def cell (i : Layer N) : Cell N := ⟨i.val / 4,(Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mpr i.isLt⟩
def layer (c : Cell N) (j : Fin 4) : Layer N := ⟨c.val * 4 + j.val,by omega⟩

@[simp] theorem cell_layer (c : Cell N) (j : Fin 4) : cell (layer c j) = c :=
  Fin.ext (by simp only [cell,layer]; omega)

def localLayer (i : Layer N) : Fin 4 := ⟨i.val % 4,by omega⟩

@[simp] theorem layer_cell (i : Layer N) : layer (cell i) (localLayer i) = i :=
  Fin.ext (by simp only [layer,cell,localLayer]; omega)

def before (i : Layer N) := if i.val = 0 then 0 else trackDegree
def after (i : Layer N) := if i.val + 1 = N*4 then 0 else trackDegree

theorem before_le (i : Layer N) : before i ≤ trackDegree := by unfold before; split <;> omega
theorem after_le (i : Layer N) : after i ≤ trackDegree := by unfold after; split <;> omega

def forward (x y : Pos N) : Prop := x.1.val + 1 = y.1.val ∧ arc x.2 y.2
def link (x y : Pos N) : Prop := forward x y ∨ forward y x

theorem link_ne {x y : Pos N} (h : link x y) : x ≠ y := by
  rintro rfl
  rcases h with ⟨h,_⟩ | ⟨h,_⟩ <;> omega

theorem link_symm {x y : Pos N} (h : link x y) : link y x := Or.symm h

noncomputable def prev (x : Pos N) := univ.filter (fun y => forward y x)
noncomputable def next (x : Pos N) := univ.filter (forward x)
noncomputable def nbr (x : Pos N) := prev x ∪ next x

@[simp] theorem in_prev {x y : Pos N} : y ∈ prev x ↔ forward y x := by simp [prev]
@[simp] theorem in_next {x y : Pos N} : y ∈ next x ↔ forward x y := by simp [next]
@[simp] theorem in_nbr {x y : Pos N} : y ∈ nbr x ↔ link x y := by simp [nbr,link,or_comm]

@[simp] theorem prev_size (x : Pos N) : (prev x).card = before x.1 := by
  unfold before
  split
  next h =>
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun y hy => by have := (in_prev.mp hy).1; omega
  next h =>
    rw [show trackDegree = (univ : Finset K).card by rw [card_univ,ZMod.card]; rfl]
    apply card_bij (fun y _ => y.2.1) (fun _ _ => mem_univ _)
    · intro a ha b hb e
      obtain ⟨i,ai⟩ := in_prev.mp ha
      obtain ⟨j,bj⟩ := in_prev.mp hb
      exact Prod.ext (Fin.ext (by omega)) (neg_injective (arc_eq (arc_neg ai) (arc_neg bj) (congrArg Neg.neg e)))
    · intro a _
      refine ⟨(⟨x.1.val-1,by omega⟩,a,x.2.2-(x.2.1-a)^2),in_prev.mpr ⟨?_,?_⟩,rfl⟩
      · change x.1.val-1+1 = x.1.val
        omega
      · exact sub_sub_cancel ..

@[simp] theorem next_size (x : Pos N) : (next x).card = after x.1 := by
  unfold after
  split
  next h =>
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun y hy => by have := (in_next.mp hy).1; omega
  next h =>
    rw [show trackDegree = (univ : Finset K).card by rw [card_univ,ZMod.card]; rfl]
    apply card_bij (fun y _ => y.2.1) (fun _ _ => mem_univ _)
    · intro a ha b hb e
      obtain ⟨i,ai⟩ := in_next.mp ha
      obtain ⟨j,bj⟩ := in_next.mp hb
      exact Prod.ext (Fin.ext (by omega)) (arc_eq ai bj e)
    · intro a _
      refine ⟨(⟨x.1.val+1,by omega⟩,a,(a-x.2.1)^2+x.2.2),in_next.mpr ⟨rfl,?_⟩,rfl⟩
      exact add_sub_cancel_right ..

theorem no_both (x : Pos N) : Disjoint (prev x) (next x) := by
  apply disjoint_left.mpr
  intro y a b
  have := (in_prev.mp a).1
  have := (in_next.mp b).1
  omega

@[simp] theorem nbr_size (x : Pos N) : (nbr x).card = before x.1 + after x.1 :=
  by rw [nbr,card_union_of_disjoint (no_both x),prev_size,next_size]

theorem overlap (x y : Pos N) (ne : x ≠ y) : (nbr x ∩ nbr y).card ≤ 2 := by
  wlog le : x.1.val ≤ y.1.val generalizing x y
  · rw [inter_comm]; exact this y x ne.symm (by omega)
  by_cases e : x.1.val = y.1.val
  · have diff : x.2 ≠ y.2 := fun h => ne (Prod.ext (Fin.ext e) h)
    have sub : nbr x ∩ nbr y ⊆ (prev x ∩ prev y) ∪ (next x ∩ next y) := by
      intro z hz
      simp only [mem_inter,in_nbr,link,forward] at hz
      simp only [mem_union,mem_inter,in_prev,in_next,forward]
      rcases hz with ⟨(⟨a,b⟩|⟨a,b⟩),(⟨c,d⟩|⟨c,d⟩)⟩ <;> first | exact .inl ⟨⟨a,b⟩,⟨c,d⟩⟩ | exact .inr ⟨⟨a,b⟩,⟨c,d⟩⟩ | omega
    apply (card_le_card sub).trans
    apply (card_union_le _ _).trans
    apply Nat.add_le_add (show _ ≤ 1 from ?_) (show _ ≤ 1 from ?_)
    · apply card_le_one.mpr
      intro u hu v hv
      simp only [mem_inter,in_prev,forward] at hu hv
      exact Prod.ext (Fin.ext (by omega)) (common_in diff hu.1.2 hu.2.2 hv.1.2 hv.2.2)
    · apply card_le_one.mpr
      intro u hu v hv
      simp only [mem_inter,in_next,forward] at hu hv
      exact Prod.ext (Fin.ext (by omega)) (common_out diff hu.1.2 hu.2.2 hv.1.2 hv.2.2)
  · have mid (u) (h : u ∈ nbr x ∩ nbr y) : forward x u ∧ forward u y := by
      simp only [mem_inter,in_nbr,link,forward] at h
      rcases h with ⟨(⟨a,b⟩|⟨a,b⟩),(⟨c,d⟩|⟨c,d⟩)⟩ <;> first | exact ⟨⟨a,b⟩,⟨c,d⟩⟩ | omega
    have sameLayer (u v) (hu : u ∈ nbr x ∩ nbr y) (hv : v ∈ nbr x ∩ nbr y) :
        u.1 = v.1 := Fin.ext ((mid _ hu).1.1.symm.trans (mid _ hv).1.1)
    by_contra! h
    obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp h
    have s := middle_sum (fun e => ab (Prod.ext (sameLayer a b ha hb) e))
      (mid _ ha).1.2 (mid _ ha).2.2 (mid _ hb).1.2 (mid _ hb).2.2
    have t := middle_sum (fun e => ac (Prod.ext (sameLayer a c ha hc) e))
      (mid _ ha).1.2 (mid _ ha).2.2 (mid _ hc).1.2 (mid _ hc).2.2
    exact bc (Prod.ext (sameLayer b c hb hc)
      (arc_eq (mid _ hb).1.2 (mid _ hc).1.2 (add_left_cancel (s.trans t.symm))))

end Lax715214Proofs.Band
