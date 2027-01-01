import Lax715214Proofs.Order

namespace Lax715214Proofs
open Machine
open Classical
noncomputable section

variable {α β I : Type} [Pack α] [Ranked α] [Pack β] [Ranked β]
    {C : Context I} {x : I → α} {l : I → List α} {s : I → Finset α}

omit [Ranked α] in
theorem wt_perm {l r : List α} (e : l.Perm r) : wt l = wt r := by
  induction e with
  | nil => rfl
  | cons _ _ ih => rw [wt_cons,wt_cons,ih]
  | swap => simp only [wt_cons];omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem wt_of_mem {x : α} {s : Finset α} (h : x ∈ s) : wt x ≤ wt s :=
  wt_mem (mem_elems.mpr h)

theorem card_le_wt (s : Finset α) : s.card ≤ wt s := by
  rw [← len_elems]
  exact len_le_wt (elems s)

theorem wt_set_bound {s : Finset α} {b : ℕ} (h : ∀ a ∈ s, wt a ≤ b) :
    wt s ≤ s.card * (b+1)+1 := by
  rw [← len_elems]
  exact wt_list_bound (fun a ha => h a (mem_elems.mp ha))

theorem wt_sub {s t : Finset α} (h : s ⊆ t) : wt s ≤ wt t * (wt t+1)+1 :=
  (wt_set_bound (fun _ hx => wt_of_mem (h hx))).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ ((Finset.card_le_card h).trans (card_le_wt t))) _)

theorem Can.empty (C : Context I) : Can C (fun _ => (∅ : Finset α)) :=
  (Can.nil (α := α) C).view (by
    intro _
    change _ = enc (Lax715214Proofs.elems (∅ : Finset α))
    rw [show Lax715214Proofs.elems (∅ : Finset α) = [] from Finset.sort_empty _])

theorem Can.singleton (h : Can C x) : Can C (fun i => ({x i} : Finset α)) :=
  (h.cons (.nil _)).view (by
    intro i
    change _ = enc (Lax715214Proofs.elems ({x i} : Finset α))
    rw [show Lax715214Proofs.elems ({x i} : Finset α) = [x i] from Finset.sort_singleton _ _])

theorem Can.card (h : Can C s) : Can C (fun i => (s i).card) :=
  h.elems.length.congr (by simp)

theorem Can.memList (h : Can C x) (k : Can C l) : Can C (fun i => x i ∈ l i) := by
  refine k.suffix (fun i r => x i ∈ r) ((Can.prop _ False).iff (by simp)) ?_ ?_
  · refine ⟨.lit 2,fun i r _ => ?_⟩
    rw [wt_prop,Budget.lit_apply]
    have := bit_le (x i ∈ r)
    omega
  · intro a _ ih
    exact (((h.inRight _ _).eq a).or ih).iff (by simp)

theorem Can.mem (h : Can C x) (k : Can C s) : Can C (fun i => x i ∈ s i) :=
  (h.memList k.elems).iff (by simp)

private def ins (a : α) (l : List α) := by
  letI := Ranked.ord (α := α)
  exact l.orderedInsert (· ≤ ·) a

private theorem Can.ins (h : Can C x) (k : Can C l) :
    Can C (fun i => Lax715214Proofs.ins (x i) (l i)) := by
  let := Ranked.ord (α := α)
  refine k.suffix (fun i r => Lax715214Proofs.ins (x i) r) (h.cons (.nil _)) ?_ ?_
  · obtain ⟨p,hp⟩ := h.size
    obtain ⟨q,hq⟩ := k.size
    refine ⟨p+q+Budget.lit 1,fun i r hr => ?_⟩
    unfold Lax715214Proofs.ins
    rw [wt_perm (List.perm_orderedInsert _ _ _),wt_cons]
    exact Nat.add_le_add_right (Nat.add_le_add (hp i) ((wt_of_suffix hr).trans (hq _))) _
  · intro a t ih
    have cx := h.inRight l (fun i r => Lax715214Proofs.ins (x i) r)
    exact ((cx.rankLe a).ite (cx.cons (a.cons t)) (a.cons ih)).congr (by
      intro j
      exact (List.orderedInsert_cons (· ≤ ·) _ _ _).symm)

private theorem elems_insert [DecidableEq α] (a : α) (s : Finset α) (ha : a ∉ s) :
    elems (insert a s) = ins a (elems s) := by
  let := Ranked.ord (α := α)
  have e : (ins a (elems s)).Perm (a :: elems s) := List.perm_orderedInsert _ _ _
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _)
    (List.Pairwise.orderedInsert _ _ (Finset.pairwise_sort _ _))
  apply (List.perm_ext_iff_of_nodup (elems_nodup _) (e.symm.nodup
    (List.nodup_cons.mpr ⟨by simpa using ha,elems_nodup _⟩))).mpr
  intro b
  rw [e.mem_iff]
  simp

theorem Can.insert [DecidableEq α] (h : Can C x) (k : Can C s) :
    Can C (fun i => insert (x i) (s i)) := by
  apply ((h.mem k).ite k.elems (h.ins k.elems)).view
  intro i
  change _ = enc (Lax715214Proofs.elems (Insert.insert (x i) (s i)))
  split
  · rename_i h
    rw [Finset.insert_eq_of_mem h]
  · rename_i h
    rw [elems_insert _ _ h]

theorem Can.toFinset [DecidableEq α] (h : Can C l) : Can C (fun i => (l i).toFinset) := by
  refine h.suffix (fun _ s => s.toFinset) ((Can.empty _).congr (by simp)) ?_ ?_
  · obtain ⟨p,hp⟩ := h.size
    refine ⟨p * (p+Budget.lit 1)+Budget.lit 1,fun i s hs => ?_⟩
    apply (wt_set_bound (b := p.atInput C i) ?_).trans
    · have hlen := (len_le_wt s).trans ((wt_of_suffix hs).trans (hp _))
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (s.toFinset_card_le.trans hlen)) _
    intro a ha
    exact (wt_mem (List.mem_toFinset.mp ha)).trans ((wt_of_suffix hs).trans (hp _))
  · intro a _ ih
    exact (a.insert ih).congr (by simp)

end
end Lax715214Proofs
