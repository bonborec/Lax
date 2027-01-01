import Lax715214Proofs.Saturated

/-! Three vertex marks suffice for an oriented selected edge. They
are chosen at the first time after the trace stops. -/

namespace Lax715214Proofs.Aux
open Finset Classical Lax528502 Lax528502.Fringes Lax228581.TwinWidth
open Lax528502Proofs.PartitionStages Lax528502Proofs.RedMerges Lax528502Proofs.FringeTrace
open Lax528502Proofs.FringeLocal Lax528502Proofs.FringeLift Lax528502Proofs.RedComponents
open Lax528502Proofs.Receivers Lax528502Proofs.AuxiliaryParts
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    {S : PartitionSequence G 2} {i j k t : ℕ} {M N A B C D F T U R X : Finset α}

def Line (S : PartitionSequence G 2) (i k : ℕ) (B C M : Finset α) :=
  ∀ j, k < j → j ≤ i → ∃ p : Finset α × Finset α,
    lifts G (S.partition j) B C = {p} ∧ redDegree G (S.partition j) p.1 = 2 ∧
    redDegree G (S.partition j) p.2 = 2 ∧ Mark M p.1 ∧ Mark M p.2 ∧
    (j = k+1 → ∀ A, Fringes.Red G (S.partition j) p.1 A → Mark M A)

theorem line (hi : i ≤ S.stepCount) (s : Selected G (S.partition i) B C) (ki : k < i)
    (good : ∀ j, k < j → j ≤ i → Continues G (S.partition j) B C) :
    ∃ M : Finset α, M.card ≤ 3 ∧ Line S i k B C M := by
  obtain ⟨p,hp,a,b⟩ := good _ (Nat.lt_succ_self k) ki
  have pm : p ∈ lifts G (S.partition (k+1)) B C := hp.symm ▸ mem_singleton_self _
  have red := (mem_lifts.mp pm).1
  obtain ⟨D,r,ne⟩ := other_neighbor red a
  have parts := stages S (ki.trans_le hi)
  obtain ⟨x,hx⟩ := parts.nonempty _ red.1
  obtain ⟨y,hy⟩ := parts.nonempty _ red.2.1
  obtain ⟨z,hz⟩ := parts.nonempty _ r.2.1
  let M : Finset α := {x,y,z}
  refine ⟨M,?_,fun j kj ji => ?_⟩
  · have l := card_insert_le x ({y,z} : Finset α)
    have m := card_insert_le y ({z} : Finset α)
    simp only [card_singleton] at m
    unfold M; omega
  obtain ⟨q,hq,c,d⟩ := good j kj ji
  obtain ⟨q',hm,u,v⟩ := ancestor_lift S (show k+1 ≤ j from kj) ji hi
    s.1.1 s.1.2.1 s.1.2.2.1 pm
  obtain rfl : q' = q := by simpa [hq] using hm
  refine ⟨_,hq,c,d,⟨x,u hx,by simp [M]⟩,⟨y,v hy,by simp [M]⟩,?_⟩
  rintro rfl A e
  have eq := singleton_inj.mp (hq.symm.trans hp)
  rw [eq] at e
  rcases neighbor_cases a.le red r ne.symm e with rfl|rfl
  · exact ⟨_,hy,by simp [M]⟩
  exact ⟨_,hz,by simp [M]⟩

def Active (S : PartitionSequence G 2) (j : ℕ) (T F C M : Finset α) : Prop :=
  Mark M T ∧ redDegree G (S.partition j) T = 2 ∧
  (∃ U, Fringes.Red G (S.partition j) T U ∧ U ⊆ C ∧ Mark M U) ∧
  (T ⊆ F → ∀ U, Fringes.Red G (S.partition j) T U → Mark M U)

def Prepared (S : PartitionSequence G 2) (i : ℕ) (B C M : Finset α) :=
  let F := fringe G S i B C
  (∀ j ≤ i, ∀ T U, Fringes.Red G (S.partition j) T U → T ⊆ B → U ⊆ C →
    (Mark M T ∧ Mark M U) ∨ T ⊆ F ∨ U ⊆ F) ∧
  (∀ j ≤ i, ∀ T ∈ S.partition j, ∀ x ∈ T, x ∈ B → x ∈ F →
    (T ⊆ F ∧ ∀ U, Fringes.Red G (S.partition j) T U → U ⊆ F ∨ U ⊆ C) ∨
    Active S j T F C M)

theorem Prepared.mono (h : Prepared S i B C M) (l : M ⊆ N) : Prepared S i B C N := by
  refine ⟨fun j hj T U e tb uc => ?_,fun j hj T ht x xt xb xf => ?_⟩
  · exact (h.1 j hj T U e tb uc).imp_left fun w =>
      ⟨w.1.mono l Subset.rfl,w.2.mono l Subset.rfl⟩
  · apply (h.2 j hj T ht x xt xb xf).imp_right
    rintro ⟨m,d,⟨U,r,u,n⟩,p⟩
    exact ⟨m.mono l Subset.rfl,d,⟨_,r,u,n.mono l Subset.rfl⟩,
      fun t A a => (p t A a).mono l Subset.rfl⟩

theorem Line.active (h : Line S i k B C M) (hi : i ≤ S.stepCount)
    (s : Selected G (S.partition i) B C) (kj : k < j) (ji : j ≤ i)
    (r : Fringes.Red G (S.partition k) F D) (fb : F ⊆ B) (dc : D ⊆ C)
    (ht : T ∈ S.partition j) {x : α} (xt : x ∈ T) (xf : x ∈ F) :
    Active S j T F C M := by
  have first (l) (kl : k < l) (li : l ≤ i) :
      ∃ U V, Fringes.Red G (S.partition l) U V ∧ V ⊆ C ∧
        F ⊆ U ∧ redDegree G (S.partition l) U = 2 ∧ Mark M U ∧ Mark M V ∧
        (l = k+1 → ∀ A, Fringes.Red G (S.partition l) U A → Mark M A) := by
    obtain ⟨p,hp,a,_,m,n,z⟩ := h l kl li
    obtain ⟨q,hq,u,_⟩ := ancestor_lift S kl.le li hi s.1.1 s.1.2.1 s.1.2.2.1
      (p := (F,D)) (mem_lifts.mpr ⟨r,fb,dc⟩)
    obtain rfl : q = p := by simpa [hp] using hq
    obtain ⟨e,_,v⟩ := mem_lifts.mp hq
    exact ⟨_,_,e,v,u,a,m,n,z⟩
  obtain ⟨U,V,e,vc,fu,d,u,v,z⟩ := first j kj ji
  obtain rfl : U = T := (stages S (ji.trans hi)).unique e.1 ht (fu xf) xt
  refine ⟨u,d,⟨_,e,vc,v⟩,fun tf => ?_⟩
  have fix (l : ℕ) (kl : k+1 ≤ l) (lj : l ≤ j) :
      U ∈ S.partition l ∧ redDegree G (S.partition l) U = 2 ∧
        (l = k+1 → ∀ A, Fringes.Red G (S.partition l) U A → Mark M A) := by
    obtain ⟨P,Q,p,_,fp,g,_,_,w⟩ := first l kl (lj.trans ji)
    have pu := refines_to S lj (ji.trans hi) p.1 ht (fp xf) xt
    have eq := Subset.antisymm pu (tf.trans fp)
    exact eq ▸ And.intro p.1 (And.intro g w)
  exact carry_to (ji.trans hi) (show k+1 ≤ j from kj)
    (fun l kl lj => ⟨(fix l kl lj).1,(fix l kl lj).2.1⟩) ((fix _ le_rfl kj).2.2 rfl)

theorem prepare (hi : i ≤ S.stepCount) (s : Selected G (S.partition i) B C) :
    ∃ M : Finset α, M.card ≤ 3 ∧ Prepared S i B C M := by
  obtain ⟨k,ki,stop,good⟩ := trace_stage S hi s
  obtain ⟨M,card,h⟩ := line hi s ki good
  have eq := fringe_at S ki stop good
  refine ⟨_,card,?_,?_⟩
  · intro j ji T U e tb uc
    have mem : (T,U) ∈ lifts G (S.partition j) B C := mem_lifts.mpr ⟨e,tb,uc⟩
    rcases lt_or_ge k j with kj|jk
    · obtain ⟨p,hp,_,_,m,n,_⟩ := h j kj ji
      obtain rfl : p = (T,U) := by simpa [hp,eq_comm] using mem
      exact .inl ⟨m,n⟩
    obtain ⟨q,hq,a,b⟩ := ancestor_lift S jk ki.le hi s.1.1 s.1.2.1 s.1.2.2.1 mem
    right
    rw [eq]
    rcases stop with none|⟨p,one,deg⟩
    · simp [none] at hq
    obtain rfl : p = q := by simpa [one,eq_comm] using hq
    rcases deg with ⟨l,r⟩|⟨l,r⟩
    · left; simpa [one,l,r] using (show T ⊆ p.1 from a)
    · right; simpa [one,l,r] using (show U ⊆ p.2 from b)
  · intro j ji T ht x xt xb xf
    rw [eq] at xf ⊢
    rcases stop with none|⟨p,one,deg⟩
    · simp [none] at xf
    obtain ⟨r,fb,dc⟩ := mem_lifts.mp (show p ∈ lifts G (S.partition k) B C by simp [one])
    rcases deg with ⟨a,b⟩|⟨a,b⟩ <;> simp [one,a,b] at xf ⊢
    · rcases le_or_gt j k with jk|kj
      · have tf := refines_to S jk (ki.le.trans hi) ht r.1 xt xf
        exact .inl ⟨tf,fun U e => inside_neighbor (ki.le.trans hi) jk tf r dc a e⟩
      exact .inr (h.active hi s kj ji r fb dc ht xt xf)
    exact False.elim (s.1.2.2.1 ((stages S hi).unique s.1.1 s.1.2.1 xb (dc xf)))

end
end Lax715214Proofs.Aux
