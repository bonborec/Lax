import Lax715214Proofs.BandControl

namespace Lax715214Proofs.Band

open Node Finset Lax528502Proofs.SequenceRelations BandwidthBudget
open scoped Classical

variable {N : ℕ} [NeZero N] {D : Spec N} {R : Rel (Vertex N)} {ρ : Var N → Bool}

def InPad (D : Spec N) (o : Owner N) (v : Vertex N) := ∃ g ∈ pad D o, v = gd g

theorem cap_pad (eq : Equivalence R) (D : Spec N) (o : Owner N) :
    Cap R (InPad D o) (amount D o) := by
  rw [← pad_card]; exact cap_direct eq _ gd

theorem cap_slots (eq : Equivalence R) (whole : Whole R) (D : Spec N) (o : Owner N) :
    Cap R (InPad D o) (span o * 256 + bonus o) :=
  (cap_index ((pad D o).image Prod.fst) Prod.fst gd (fun g => g ∈ pad D o)
    (fun _ m => mem_image_of_mem _ m) (fun _ _ _ _ e => whole.bits eq e)).weaken (pad_slots D o)

def incident (n : ℕ) (z : Var N) (v : Vertex N) :=
  ∃ s : Signal N, relevant n s.1.1 z ∧ v = sig s

omit [NeZero N] in
theorem cap_incident (eq : Equivalence R) (n : ℕ) (z : Var N) :
    Cap R (incident n z) 4056 := by
  let c : Finset ℕ := {z.1.1.val,z.1.1.val+1,z.1.1.val-n}
  have small : c.card ≤ 3 := (card_insert_le ..).trans (Nat.succ_le_succ card_le_two)
  let s := c ×ˢ (univ : Finset (Fin 4 × Point × Bool))
  let f (a : Signal N) := ((cell a.1.1).val,localLayer a.1.1,a.1.2,a.2)
  have size : s.card ≤ 4056 := by
    simp only [s,card_product,card_univ,Fintype.card_prod,Fintype.card_fin,ZMod.card,Fintype.card_bool]
    omega
  apply Cap.weaken _ size
  apply cap_index s f sig (fun a => relevant n a.1.1 z)
  · intro a h
    simp only [s,mem_product,mem_univ,and_true,c,mem_insert,mem_singleton,f]
    unfold relevant at h
    omega
  · intro a b _ _ h
    simp only [f,Prod.mk.injEq,Fin.val_inj] at h
    have e : a.1.1 = b.1.1 := by rw [← layer_cell a.1.1,← layer_cell b.1.1,h.1,h.2.1]
    have same : a = b := Prod.ext (Prod.ext e h.2.2.1) h.2.2.2
    rw [same]
    exact eq.refl _

def sees (s : Finset (Pos N)) (v : Vertex N) :=
  ∃ p ∈ s, ∃ b : Bool, v = sig (p,b)

omit [NeZero N] in
theorem cap_both (eq : Equivalence R) (s : Finset (Pos N)) :
    Cap R (sees s) (s.card * 2) := by
  have a := cap_direct eq (s ×ˢ (univ : Finset Bool)) sig
  rw [card_product,card_univ,Fintype.card_bool] at a
  apply a.sub
  rintro _ ⟨p,h,b,rfl⟩
  exact ⟨_,mem_product.mpr ⟨h,mem_univ _⟩,rfl⟩

omit [NeZero N] in
theorem cap_paired (eq : Equivalence R) (s : Finset (Pos N)) (ok : ∀ p ∈ s, Paired R p) :
    Cap R (sees s) s.card := by
  apply cap_image s (fun p => sig (p,false))
  rintro _ ⟨p,h,b,rfl⟩
  refine ⟨_,h,?_⟩
  cases b
  · exact eq.refl _
  · exact eq.symm (ok _ h)

def litTargets (l : Lit N) (v : Vertex N) := ∃ t, designates l t ∧ v = tri t
def targets (s : Finset (Lit N)) (v : Vertex N) := ∃ l ∈ s, litTargets l v

omit [NeZero N] in
theorem cap_literal (eq : Equivalence R) (l : Lit N) : Cap R (litTargets l) 2 := by
  have a := cap_direct eq univ (fun b => tri (target l b))
  rw [card_univ,Fintype.card_bool] at a
  apply a.sub
  rintro _ ⟨t,⟨e,d|d⟩,rfl⟩
  · exact ⟨false,mem_univ _,congrArg Node.tri (Prod.ext e d)⟩
  · exact ⟨true,mem_univ _,congrArg Node.tri (Prod.ext e d)⟩

omit [NeZero N] in
theorem cap_targets (eq : Equivalence R) (s : Finset (Lit N)) :
    Cap R (targets s) (s.card * 2) :=
  cap_fin _ litTargets (fun l _ => cap_literal eq l) (fun _ h => h)

omit [NeZero N] in
theorem cap_hit (eq : Equivalence R) {l : Lit N} (h : Hit R l) : Cap R (litTargets l) 1 := by
  apply cap_one (tri (l.1,none))
  rintro _ ⟨t,⟨e,d|d⟩,rfl⟩
  · rw [show t = (l.1,none) from Prod.ext e d]
    exact eq.refl _
  · rw [show t = (l.1,some l.2.2) from Prod.ext e d]
    exact eq.symm h

omit [NeZero N] in
theorem cap_clause (eq : Equivalence R) (sat : Sat D ρ) (done : Done ρ R) (i : Layer N) :
    Cap R (targets (D.clause i)) (clauseCost (D.clause i).card) := by
  rcases (D.clause i).eq_empty_or_nonempty with h|h
  · apply cap_empty; simp [targets,h]
  obtain ⟨l,m,e⟩ := sat _ h
  have hit : Hit R l := by unfold Hit; rw [← e]; exact done _
  have both := (cap_hit eq hit).add (cap_targets eq ((D.clause i).erase l))
  have sz := card_erase_add_one m
  have bound : 1+((D.clause i).erase l).card*2 ≤ clauseCost (D.clause i).card := by
    unfold clauseCost; split <;> omega
  apply (both.weaken bound).sub
  rintro v ⟨a,ma,t⟩
  by_cases k : a = l
  · exact .inl (k ▸ t)
  · exact .inr ⟨_,mem_erase.mpr ⟨k,ma⟩,t⟩

end Lax715214Proofs.Band
