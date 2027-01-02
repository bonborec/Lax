import Lax715214Proofs.BandCells

namespace Lax715214Proofs.Band

open Node Finset Lax528502Proofs.SequenceRelations BandwidthBudget
open scoped Classical

variable {N : ℕ} [NeZero N] {D : Spec N} {R : Rel (Vertex N)} {ρ : Var N → Bool}

def bin (g : Group N) := g.val / 120
def binned (ρ : Var N → Bool) := tags Prod.fst (key ρ) (fun a => bin a.1.1)

theorem bin_rail {g h : Group N} (e : bin g = bin h) : groupRail g = groupRail h := by
  apply railNo_inj
  rw [railNo_groupRail,railNo_groupRail]
  unfold bin at e
  omega

def sides (n i : ℕ) : Finset ℕ := {i,i-1,i+1,0,n-1}

theorem sides_small (n i : ℕ) : (sides n i).card ≤ 5 :=
  (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
    (Nat.succ_le_succ ((card_insert_le ..).trans (Nat.succ_le_succ card_le_two)))))

theorem close_bin {g h : Group N} (e : h ∈ five g) : bin h ∈ sides (200*N) (bin g) := by
  have := close_val e
  have := g.val_lt
  have := h.val_lt
  simp only [sides,bin,Nat.dist,mem_insert,mem_singleton] at *
  omega

theorem close_bundle {g h : Group N} (e : h ∈ five g) :
    railNo (groupRail h) ∈ sides (2*N) (railNo (groupRail g)) := by
  have := close_rail e
  have := railNo_lt (groupRail g)
  have := railNo_lt (groupRail h)
  simp only [sides,Nat.dist,mem_insert,mem_singleton] at *
  omega

theorem cap_small_bins (low : Ref (grouped ρ) R) (s : Finset ℕ) :
    Cap R (fun v => ∃ a : Guard N, bin a.1.1 ∈ s ∧ v = gd a) (s.card * 120) := by
  rw [← card_range 120,← card_product]
  apply cap_index (s ×ˢ range 120) (fun a : Guard N => (bin a.1.1,a.1.1.val%120)) gd
    (fun a => bin a.1.1 ∈ s)
  · exact fun _ h => mem_product.mpr ⟨h,mem_range.mpr (by omega)⟩
  · intro a b _ _ h
    simp only [Prod.mk.injEq,bin] at h
    have e : a.1.1 = b.1.1 := ZMod.val_injective _ (by omega)
    exact low (congrArg Node.gd e)

theorem cap_bins (low : Ref (binned ρ) R) (s : Finset ℕ) :
    Cap R (fun v => ∃ a : Guard N, railNo (groupRail a.1.1) ∈ s ∧ v = gd a) (s.card * 100) := by
  rw [← card_range 100,← card_product]
  apply cap_index (s ×ˢ range 100)
    (fun a : Guard N => (railNo (groupRail a.1.1),bin a.1.1%100)) gd
    (fun a => railNo (groupRail a.1.1) ∈ s)
  · exact fun _ h => mem_product.mpr ⟨h,mem_range.mpr (by omega)⟩
  · intro a b _ _ h
    simp only [Prod.mk.injEq,bin,railNo_groupRail] at h
    have e : bin a.1.1 = bin b.1.1 := by unfold bin; omega
    exact low (congrArg Node.gd e)

theorem inter_group (D : Spec N) (c : Control ρ R) (whole : Whole R)
    (high : Ref R (bundled ρ))
    (near : ∀ a : Guard N, Cap R (fun v => ∃ b g : Guard N,
      R (gd a) (gd b) ∧ g.1.1 ∈ five b.1.1 ∧ v = gd g) 600) :
    Fits (Edge D) R threshold := by
  apply late_safe c whole
  intro a
  have b := (cap_core c.eq (site (gd a)).val).add (near a)
  apply (b.weaken (l := threshold) (by decide)).support c.eq
  intro u v r e
  have same : site (gd a) = site u := bundled_site ρ (high r)
  obtain ⟨b,rfl⟩ := c.guard _ _ r
  cases v with
  | sig s => exact .inl ⟨congrArg Fin.val ((attached_cell e).symm.trans same.symm),plain_sig _⟩
  | tri t => exact .inl ⟨congrArg Fin.val ((attached_cell e).symm.trans same.symm),plain_tri _⟩
  | gd g => exact .inr ⟨_,_,r,guard_close e,rfl⟩

theorem bins_refine (ρ : Var N → Bool) : Ref (binned ρ) (bundled ρ) :=
  tag_ref (fun _ _ h => h) (fun _ _ h => h) (fun _ _ e => bin_rail e)

theorem pack_bins (D : Spec N) (ρ : Var N → Bool) :
    Run (Edge D) threshold (grouped ρ) (binned ρ) := by
  have le : Ref (grouped ρ) (binned ρ) :=
    tag_ref (fun _ _ h => h) (fun _ _ h => h) (fun _ _ e => congrArg bin e)
  apply run_between (tags_eqv ..) (tags_eqv ..) le
  intro r eq low high
  have endRef := high.trans (bins_refine ρ)
  apply inter_group D (control_of eq endRef) (fun _ => low rfl) endRef
  intro a
  have cap := cap_small_bins low (sides (200*N) (bin a.1.1))
  apply (cap.weaken (l := 600) (Nat.mul_le_mul_right 120 (sides_small ..))).sub
  rintro _ ⟨b,g,r,m,rfl⟩
  have e : bin a.1.1 = bin b.1.1 := Node.gd.inj (high r)
  exact ⟨g,by rw [e]; exact close_bin m,rfl⟩

theorem pack_bundles (D : Spec N) (ρ : Var N → Bool) :
    Run (Edge D) threshold (binned ρ) (bundled ρ) := by
  apply run_between (tags_eqv ..) (tags_eqv ..) (bins_refine ρ)
  intro r eq low high
  apply inter_group D (control_of eq high) (fun _ => low rfl) high
  intro a
  have cap := cap_bins low (sides (2*N) (railNo (groupRail a.1.1)))
  apply (cap.weaken (l := 600) (by have := sides_small (2*N) (railNo (groupRail a.1.1)); omega)).sub
  rintro _ ⟨b,g,r,m,rfl⟩
  have e : groupRail a.1.1 = groupRail b.1.1 := Node.gd.inj (high r)
  exact ⟨g,by rw [e]; exact close_bundle m,rfl⟩

theorem through_cells (sat : Sat D ρ) : Run (Edge D) threshold Eq (By site) :=
  (early sat).trans ((halve_run D ρ).trans ((group_run D ρ).trans
    ((pack_bins D ρ).trans ((pack_bundles D ρ).trans (cell_run D ρ)))))

end Lax715214Proofs.Band
