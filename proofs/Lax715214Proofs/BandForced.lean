import Lax715214Proofs.BandLock

namespace Lax715214Proofs.Band

open Node Finset Lax528502Proofs.SequenceRelations BandwidthBudget
open scoped Classical

variable {N : ℕ} [NeZero N] {D : Spec N} {R : Rel (Vertex N)}
  {x u v : Vertex N} {o q : Owner N} {s t w : Signal N}

structure Locked (D : Spec N) (R : Rel (Vertex N)) : Prop where
  eq : Equivalence R
  free : Free R
  safe : Fits (Edge D) R threshold

def Varies (R : Rel (Vertex N)) (x : Vertex N) (o : Owner N) :=
  ∃ u v, R x u ∧ R x v ∧ Plain u ∧ Plain v ∧ serves o u ∧ ¬serves o v

def OnPads (D : Spec N) (O : Finset (Owner N)) (v : Vertex N) :=
  ∃ o ∈ O, ∃ g ∈ pad D o, v = gd g

theorem on_pads_pack (h : Locked D R) (O : Finset (Owner N)) :
    Pack R (OnPads D O) (∑ o ∈ O, amount D o) := by
  let s := O.biUnion (pad D)
  have size : s.card = ∑ o ∈ O, amount D o := by
    dsimp [s]
    rw [card_biUnion]
    · exact sum_congr rfl fun _ _ => pad_card _ _
    · exact fun _ _ _ _ ne => pad_disjoint _ ne
  rw [← size]
  apply pack_image h.eq s gd
  · intro g hg
    obtain ⟨o,ho,m⟩ := mem_biUnion.mp hg
    exact ⟨o,ho,g,m,rfl⟩
  · exact fun _ _ _ _ r => h.free.distinct r

theorem pads_red (h : Locked D R) (p : Plain x) {O : Finset (Owner N)}
    (varies : ∀ o ∈ O, Varies R x o) (a : OnPads D O v) : mixed (Edge D) R x v := by
  obtain ⟨o,ho,g,hg,rfl⟩ := a
  obtain ⟨u,v,ru,rv,pu,pv,yes,no⟩ := varies _ ho
  exact mixed_of_diff h.eq (h.eq.symm ru) (h.eq.symm rv) (h.free.apart h.eq p _)
    (by rw [pad_gd hg pu,pad_gd hg pv]; exact fun e => no (e.mp yes))

theorem pads_charge (h : Locked D R) (p : Plain x) (O : Finset (Owner N))
    (varies : ∀ o ∈ O, Varies R x o) :
    ∑ o ∈ O, amount D o ≤ threshold :=
  ((on_pads_pack h O).sub (fun _ a => pads_red h p varies a)).le h.eq (h.safe x)

theorem pads_plus (h : Locked D R) (p : Plain x) (O : Finset (Owner N))
    (varies : ∀ o ∈ O, Varies R x o) {k : ℕ}
    (other : Pack R (fun y => Plain y ∧ mixed (Edge D) R x y) k) :
    (∑ o ∈ O, amount D o) + k ≤ threshold := by
  have all := (on_pads_pack h O).add other h.eq (by
    rintro _ y ⟨_,_,g,_,rfl⟩ ⟨hp,_⟩ r
    exact hp _ (h.free _ _ r))
  exact (all.sub (fun _ t => t.elim (pads_red h p varies) And.right)).le h.eq (h.safe x)

theorem Locked.triplet (h : Locked D R) {t : Triple N} (r : R (tri t) v) :
    ∃ b, v = tri (t.1,b) := by
  by_contra ne
  let o : Owner N := .choice (t.1,none)
  have bad : ¬ serves o v := by
    intro sv
    cases v with
    | tri u =>
      change u.1 = t.1 ∧ _ at sv
      exact ne ⟨u.2,by rw [← sv.1]⟩
    | _ => contradiction
  have bound := pads_charge h (plain_tri t) {o} (by
    intro q hq
    rw [mem_singleton.mp hq]
    exact ⟨_,_,h.eq.refl _,r,plain_tri _,h.free.plain h.eq r (plain_tri _),⟨rfl,.inl rfl⟩,bad⟩)
  rw [sum_singleton,show amount D o = 16384 by simp [o,amount,optionLen]] at bound
  exact (by decide : ¬16384 ≤ threshold) bound

theorem Locked.tri_eq (h : Locked D R) {a b : Triple N} (r : R (tri a) (tri b)) : a.1 = b.1 := by
  obtain ⟨c,e⟩ := h.triplet r
  have := congrArg Prod.fst (Node.tri.inj e.symm)
  exact this

theorem Locked.cross (h : Locked D R) (s : Signal N) (t : Triple N) :
    ¬ R (sig s) (tri t) := by
  intro r
  obtain ⟨_,e⟩ := h.triplet (h.eq.symm r)
  contradiction

theorem Locked.leaves (h : Locked D R) (z : Var N) :
    ¬R (tri (z,some false)) (tri (z,some true)) := by
  intro r
  let t (b : Bool) : Triple N := (z,some b)
  have bound := pads_charge h (plain_tri (t false)) {.choice (t false),.choice (t true)} (by
    intro o ho
    rcases mem_insert.mp ho with rfl|e
    · exact ⟨_,_,h.eq.refl _,r,plain_tri _,plain_tri _,⟨rfl,.inr rfl⟩,by simp [serves,t]⟩
    · rw [mem_singleton.mp e]
      exact ⟨_,_,r,h.eq.refl _,plain_tri _,plain_tri _,⟨rfl,.inr rfl⟩,by simp [serves,t]⟩)
  rw [sum_insert (by simp [t]),sum_singleton,show amount D (.choice (t false)) = 8192 by simp [t,amount,optionLen],
    show amount D (.choice (t true)) = 8192 by simp [t,amount,optionLen]] at bound
  exact (by decide : ¬8192 + 8192 ≤ threshold) bound

theorem Locked.no_three (h : Locked D R) (st : R (sig s) (sig t)) (sw : R (sig s) (sig w))
    (a : s ≠ t) (b : s ≠ w) (c : t ≠ w) : False := by
  have bound := pads_charge h (plain_sig s) {.single s,.single t,.single w} (by
    intro o ho
    simp only [mem_insert,mem_singleton] at ho
    rcases ho with rfl|rfl|rfl
    · exact ⟨_,_,h.eq.refl _,st,plain_sig _,plain_sig _,rfl,a.symm⟩
    · exact ⟨_,_,st,h.eq.refl _,plain_sig _,plain_sig _,rfl,a⟩
    · exact ⟨_,_,sw,h.eq.refl _,plain_sig _,plain_sig _,rfl,b⟩)
  simp [a,b,c,amount,threshold] at bound
  have := quota_size D s
  have := quota_size D t
  have := quota_size D w
  omega

end Lax715214Proofs.Band
