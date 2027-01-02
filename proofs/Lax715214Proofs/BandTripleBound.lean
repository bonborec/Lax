import Lax715214Proofs.BandSupport

namespace Lax715214Proofs.Band

open Node Finset Lax528502Proofs.SequenceRelations BandwidthBudget
open scoped Classical

variable {N : ℕ} [NeZero N] {D : Spec N} {R : Rel (Vertex N)} {ρ : Var N → Bool}
  {t u : Triple N}

def prefer (ρ : Var N → Bool) (t : Triple N) := t.2.getD (ρ t.1)

omit [NeZero N] in
theorem key_fst (e : key ρ t = key ρ u) : t.1 = u.1 := by
  have := congrArg Prod.fst e
  exact this

omit [NeZero N] in
theorem prefer_key (ρ : Var N → Bool) (t : Triple N) : prefer ρ (key ρ t) = prefer ρ t := by
  simp only [prefer,key]
  split
  · rename_i h
    rw [h]; rfl
  · rfl

omit [NeZero N] in
theorem leaf_key (e : key ρ t = key ρ u) (n : u.2 ≠ none) : u = (t.1,some (prefer ρ t)) := by
  have h := (prefer_key ρ t).symm.trans ((congrArg (prefer ρ) e).trans (prefer_key ρ u))
  refine Prod.ext (key_fst e).symm ?_
  rw [h]
  unfold prefer
  cases e' : u.2
  · contradiction
  · rfl

theorem common_complete (c : Control ρ R) (fine : Fine R) {g : Guard N}
    (m : g ∈ pad D (.choice (t.1,none))) (e : Crosses (Edge D) R (tri t) (gd g)) : False := by
  apply e.impossible
  intro x y r s
  obtain ⟨v,rfl,k⟩ := c.triple _ _ r
  obtain ⟨h,rfl⟩ := c.guard _ _ s
  have eq := fine s
  have b : h ∈ pad D (.choice (t.1,none)) := by
    have := choice_whole (x := g.1) (b := g.2) m h.2
    rwa [eq] at this
  exact (pad_gd b (plain_tri _)).mpr ⟨(key_fst k).symm,.inl rfl⟩

def triCover (D : Spec N) (ρ : Var N → Bool) (R : Rel (Vertex N)) (t : Triple N)
    (x : Vertex N) :=
  InPad D (.choice (t.1,some (prefer ρ t))) x ∨
    (¬Fine R ∧ InPad D (.choice (t.1,none)) x)

set_option maxRecDepth 4096 in
theorem cap_tri_cover (c : Control ρ R) (mode : Fine R ∨ Whole R) (D : Spec N) (t : Triple N) :
    Cap R (triCover D ρ R t) 12288 := by
  let a := Owner.choice (t.1,some (prefer ρ t))
  let b := Owner.choice (t.1,none)
  rcases mode with f|w
  · have size : amount D a ≤ 12288 := by simp [a,amount,optionLen]
    exact ((cap_pad c.eq D a).weaken size).sub fun x h =>
      h.resolve_right (fun k => k.1 f)
  · have size : span a*256+bonus a+(span b*256+bonus b) ≤ 12288 := by
      simp [a,b,span,bonus,optionLen]
    exact (((cap_slots c.eq w D a).add (cap_slots c.eq w D b)).weaken size).sub
      fun _ h => h.imp id And.right

theorem triple_bound (c : Control ρ R) (mode : Fine R ∨ Whole R) (D : Spec N) (t : Triple N) :
    Cap R (mixed (Edge D) R (tri t)) threshold := by
  have bound := (cap_tri_cover c mode D t).add (cap_incident c.eq D.cols t.1)
  apply (bound.weaken (by decide : 12288 + 4056 ≤ threshold)).red_direct c.eq
  intro a b r e
  obtain ⟨u,rfl,k⟩ := c.triple _ _ r
  have h := key_fst k
  cases b with
  | tri t => exact False.elim e.edge
  | sig s =>
    obtain ⟨l,m,_,d⟩ := (show testEdge D s u from e.edge)
    exact .inr ⟨s,by rw [h,d.1]; exact D.near _ _ m,rfl⟩
  | gd g =>
    have pads := (attached_tri (D := D) g u).mp e.edge
    by_cases common : g ∈ pad D (.choice (u.1,none))
    · exact .inl (.inr ⟨fun f => common_complete c f common e,
        g,by rw [h]; exact common,rfl⟩)
    · have only := pads.resolve_left common
      have ne : u.2 ≠ none := fun h => common (by rwa [← h])
      exact .inl (.inl ⟨g,by rw [← leaf_key k ne]; exact only,rfl⟩)

end Lax715214Proofs.Band
