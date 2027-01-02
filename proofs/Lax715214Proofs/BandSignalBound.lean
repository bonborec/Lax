import Lax715214Proofs.BandTripleBound

namespace Lax715214Proofs.Band

open Node Finset Lax528502Proofs.SequenceRelations BandwidthBudget
open scoped Classical

variable {N : ℕ} [NeZero N] {D : Spec N} {R : Rel (Vertex N)} {ρ : Var N → Bool} {s : Signal N}

theorem shared_complete (c : Control ρ R) (fine : Fine R) {g : Guard N}
    (m : g ∈ pad D (.shared s.1)) (e : Crosses (Edge D) R (sig s) (gd g)) : False := by
  apply e.impossible
  intro x y r t
  obtain ⟨b,rfl⟩ := c.signal _ _ r
  obtain ⟨h,rfl⟩ := c.guard _ _ t
  have eq := fine t
  have a : h ∈ pad D (.shared s.1) := by
    have := shared_whole (x := g.1) (b := g.2) m h.2
    rwa [eq] at this
  exact (pad_gd a (plain_sig _)).mpr rfl

theorem signal_cap (c : Control ρ R) {k l m : ℕ} {p : Vertex N → Prop}
    (guards : Cap R p k)
    (pick : ∀ b : Bool, ∀ g, R (sig s) (sig (s.1,b)) →
      Crosses (Edge D) R (sig (s.1,b)) (gd g) → p (gd g))
    (ns : Cap R (sees (nbr s.1)) l) (ts : Cap R (targets (D.clause s.1.1)) m)
    (cost : k+l+m ≤ threshold) :
    Cap R (mixed (Edge D) R (sig s)) threshold := by
  apply (((guards.add ns).add ts).weaken cost).red_direct c.eq
  intro u v r e
  obtain ⟨b,rfl⟩ := c.signal _ _ r
  cases v with
  | sig t => exact .inl (.inr ⟨_,in_nbr.mpr e.edge.1,t.2,rfl⟩)
  | tri t =>
    obtain ⟨a,ma,_,d⟩ := (show testEdge D (s.1,b) t from e.edge)
    exact .inr ⟨a,ma,t,d,rfl⟩
  | gd g => exact .inl (.inl (pick _ _ r e))

omit [NeZero N] in
theorem ordinary_signal (c : Control ρ R) (s : Signal N) :
    Cap R (sees (nbr s.1)) 52 := by
  apply (cap_both c.eq (nbr s.1)).weaken
  rw [nbr_size]
  have := before_le s.1.1
  have := after_le s.1.1
  unfold trackDegree at *
  omega

theorem single_bound (c : Control ρ R) (D : Spec N) (s : Signal N) (ne : ¬ Paired R s.1) :
    Cap R (mixed (Edge D) R (sig s)) threshold := by
  have a := (cap_pad c.eq D (.single s)).add (cap_pad c.eq D (.shared s.1))
  refine signal_cap c a ?_ (ordinary_signal c s) (cap_targets c.eq _) ?_
  · intro b g r e
    have same := pair_bits c.eq ne (a := s.2) (b := b) r
    have m := (attached_sig (D := D) g s).mp (by rw [← same] at e; exact e.edge)
    exact m.imp (fun h => ⟨g,h,rfl⟩) (fun h => ⟨g,h,rfl⟩)
  · have := quota_size D s
    have := D.small s.1.1
    simp only [amount,threshold]
    split <;> omega

theorem late_signal_bound (c : Control ρ R) (whole : Whole R) (D : Spec N) (s : Signal N) :
    Cap R (mixed (Edge D) R (sig s)) threshold := by
  have a := (cap_slots c.eq whole D (.single (s.1,false))).add
    (cap_slots c.eq whole D (.single (s.1,true)))
  refine signal_cap c (a.add (cap_slots c.eq whole D (.shared s.1))) ?_
    (ordinary_signal c s) (cap_targets c.eq _) ?_
  · intro b g _ e
    rcases (attached_sig (D := D) g (s.1,b)).mp e.edge with m|m
    · cases b
      · exact .inl (.inl ⟨_,m,rfl⟩)
      · exact .inl (.inr ⟨_,m,rfl⟩)
    · exact .inr ⟨_,m,rfl⟩
  · have := D.small s.1.1
    simp only [span,bonus,threshold]
    split <;> omega

theorem tested_bound (c : Control ρ R) (sat : Sat D ρ) (fine : Fine R) (done : Done ρ R)
    (s : Signal N) (paired : ∀ p ∈ prev s.1, Paired R p) :
    Cap R (mixed (Edge D) R (sig s)) threshold := by
  have a := (cap_pad c.eq D (.single (s.1,false))).add (cap_pad c.eq D (.single (s.1,true)))
  have b := (cap_paired c.eq _ paired).add (cap_both c.eq (next s.1))
  refine signal_cap c a ?_ (b.sub ?_) (cap_clause c.eq sat done _) ?_
  · intro b g _ e
    rcases (attached_sig (D := D) g (s.1,b)).mp e.edge with m|m
    · cases b
      · exact .inl ⟨_,m,rfl⟩
      · exact .inr ⟨_,m,rfl⟩
    · exact (shared_complete c fine m e).elim
  · rintro _ ⟨p,h,b,rfl⟩
    exact (mem_union.mp h).imp (fun m => ⟨_,m,b,rfl⟩) (fun m => ⟨_,m,b,rfl⟩)
  · simp only [amount,quota_sum,prev_size,next_size]
    have := pad_exact D s.1.1
    omega

end Lax715214Proofs.Band
