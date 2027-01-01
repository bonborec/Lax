import Lax715214Proofs.Scan
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Data.List.Lex

namespace Lax715214Proofs
open Machine
open Classical
noncomputable section

/-- An order with an effective comparison, used for the canonical
representation of a finite set. -/
class Ranked (α : Type) [Pack α] where
  ord : LinearOrder α
  test : ∀ {I : Type} {C : Context I} {a b : I → α}, Can C a → Can C b →
    Can C (fun i => @LT.lt α ord.toLT (a i) (b i))

variable {α β I : Type} [Pack α] [Pack β] [Ranked α] [Ranked β]
    {C : Context I} {a b : I → α}

instance : Ranked ℕ := ⟨inferInstance,Can.lt⟩

abbrev rankLt (a b : α) : Prop := letI := Ranked.ord (α := α); a < b
abbrev rankLe (a b : α) : Prop := letI := Ranked.ord (α := α); a ≤ b

theorem Can.rankLt (h : Can C a) (k : Can C b) :
    Can C (fun i => Lax715214Proofs.rankLt (a i) (b i)) := Ranked.test h k

theorem Can.rankLe (h : Can C a) (k : Can C b) :
    Can C (fun i => Lax715214Proofs.rankLe (a i) (b i)) := by
  let := Ranked.ord (α := α)
  exact (k.rankLt h).not.iff (fun _ => not_lt)

theorem Can.eq (h : Can C a) (k : Can C b) : Can C (fun i => a i = b i) := by
  let := Ranked.ord (α := α)
  exact ((h.rankLe k).and (k.rankLe h)).iff (fun _ => le_antisymm_iff.symm)

instance : Ranked (α × β) := by
  letI := Ranked.ord (α := α)
  letI := Ranked.ord (α := β)
  refine ⟨LinearOrder.lift' toLex toLex.injective,?_⟩
  intro I C a b ha hb
  exact ((ha.fst.rankLt hb.fst).or ((ha.fst.eq hb.fst).and
    (ha.snd.rankLt hb.snd))).iff (fun _ => Prod.Lex.toLex_lt_toLex.symm)

private theorem list_lt {l r : I → List α} (hl : Can C l) (hr : Can C r) :
    letI := Ranked.ord (α := α)
    Can C (fun i => l i < r i) := by
  let := Ranked.ord (α := α)
  let n := fun i => (l i).length + (r i).length
  let f := fun i j => (l i).drop (n i - j) < (r i).drop (n i - j)
  have hn : Can C n := hl.length.add hr.length
  have init : Can C (fun i => f i 0) := by
    refine (Can.prop C False).iff ?_
    intro i
    unfold f n
    rw [Nat.sub_zero,List.drop_eq_nil_of_le (Nat.le_add_right _ _),
      List.drop_eq_nil_of_le (Nat.le_add_left _ _)]
    simp
  refine (hn.iterate (f := f) init ⟨.lit 2,?_⟩ ?_).iff (by simp [f])
  · intro i j _
    rw [wt_prop,Budget.lit_apply]
    have := bit_le (f i j)
    omega
  intro idx ih
  let p := fun j : Round n => (n j.1 - (j.2.val + 1))
  have cp : Can (C.round n f) p := (hn.inRound _ _).sub (idx.add (.lit _ 1))
  let x := fun j : Round n => (l j.1).drop (p j)
  let y := fun j : Round n => (r j.1).drop (p j)
  have hx : Can (C.round n f) x := (hl.inRound _ _).drop cp
  have hy : Can (C.round n f) y := (hr.inRound _ _).drop cp
  have ih' : Can (C.round n f) (fun j => (x j).tail < (y j).tail) := by
    apply ih.iff
    intro j
    have e : j.2.val < n j.1 := j.2.isLt
    have pe : p j+1 = n j.1 - j.2.val := by unfold p; omega
    simp [f,x,y,List.tail_drop,pe]
  change Can _ (fun j => x j < y j)
  apply hx.listNonempty.byCases
  · let π := (Subtype.val : {j // x j ≠ []} → Round n)
    have cx := (hx.pull π).head (fun j => j.property)
    apply (hy.pull π).listNonempty.byCases
    · let ρ := (Subtype.val : {j // y (π j) ≠ []} → Subtype (fun j => x j ≠ []))
      have cy := ((hy.pull π).pull ρ).head (fun j => j.property)
      apply (((cx.pull ρ).rankLt cy).or (((cx.pull ρ).eq cy).and ((ih'.pull π).pull ρ))).iff
      intro j
      exact (List.cons_lt_cons_iff (a := (x j.val.val).head j.val.property)
        (b := (y j.val.val).head j.property) (l₁ := (x j.val.val).tail)
        (l₂ := (y j.val.val).tail)).symm.trans (by simp)
    · apply (Can.prop _ False).iff
      intro j
      have e : y j.val.val = [] := not_not.mp j.property
      rw [e];simp
  · apply (hy.listNonempty.pull _).iff
    intro j
    rw [not_not.mp j.property]
    cases y j.val <;> simp

instance : Ranked (List α) := by
  letI := Ranked.ord (α := α)
  exact ⟨inferInstance,list_lt⟩

def elems (s : Finset α) : List α := by
  letI := Ranked.ord (α := α)
  exact s.sort (· ≤ ·)

@[simp] theorem mem_elems {s : Finset α} {x : α} : x ∈ elems s ↔ x ∈ s := Finset.mem_sort _
@[simp] theorem len_elems (s : Finset α) : (elems s).length = s.card := Finset.length_sort _
theorem elems_nodup (s : Finset α) : (elems s).Nodup := Finset.sort_nodup _ _

theorem elems_inj : Function.Injective (elems (α := α)) := by
  intro s t h
  ext x
  rw [← mem_elems,← mem_elems,h]

instance : Pack (Finset α) := ⟨fun s => enc (elems s)⟩

theorem Can.elems {s : I → Finset α} (h : Can C s) :
    Can C (fun i => Lax715214Proofs.elems (s i)) := h.view (fun _ => rfl)

instance : Ranked (Finset α) := by
  letI := Ranked.ord (α := List α)
  refine ⟨LinearOrder.lift' elems elems_inj,?_⟩
  intro I C f g h k
  exact h.elems.rankLt k.elems

end
end Lax715214Proofs
