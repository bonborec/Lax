import Lax715214Proofs.Region

/-! Mixed parts are saturated. Both ends of every red edge between
opposite pure parts contain marks throughout the early phase. -/

namespace Lax715214Proofs.Aux
open Finset Classical Lax528502 Lax528502.Fringes Lax228581.TwinWidth
open Lax528502Proofs.PartitionStages Lax528502Proofs.RedMerges Lax528502Proofs.FringeTrace
open Lax528502Proofs.FringeLocal Lax528502Proofs.FringeLift Lax528502Proofs.RedComponents
open Lax528502Proofs.Receivers Lax528502Proofs.AuxiliaryParts
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    {S : PartitionSequence G 2} {i j k t : ℕ} {M N A B C D F T U R X : Finset α}

theorem mixed (hi : i ≤ S.stepCount) (m : Ready S i R M) (ji : j ≤ i) (ht : T ∈ S.partition j)
    {x y : α} (xt : x ∈ T) (yt : y ∈ T)
    (diff : ¬(x ∈ region S i R ↔ y ∈ region S i R)) :
    Mark M T ∧ redDegree G (S.partition j) T = 2 := by
  obtain ⟨B,hb,tb⟩ := refines S ji hi ht
  have someFlip : ∃ v ∈ T, Flip S i R B v := by
    by_contra! h
    exact diff ((not_not.mp (h x xt)).trans (not_not.mp (h y yt)).symm)
  obtain ⟨v,hv,f⟩ := someFlip
  obtain ⟨C,s,o⟩ := sent hi hb (tb hv) f
  rcases (m _ _ s.1 o).2 j ji T ht v hv (tb hv) s.2 with ⟨tf,_⟩|a
  · have u := fun {z : α} (hz : z ∈ T) => actual (R := R) hi s.1 (s.witness hi (tb hv)).1 (tf hz)
    exact False.elim (diff ((u xt).trans (u yt).symm))
  exact ⟨a.1,a.2.1⟩

theorem flip_of_same (hj : j ≤ S.stepCount)
    (e : Fringes.Red G (S.partition j) T U)
    (cross : ∀ x ∈ T, ∀ y ∈ U, ¬(x ∈ region S i R ↔ y ∈ region S i R))
    {x : α} (xt : x ∈ T) (f : Flip S i R B x) :
    ∀ a ∈ T, Flip S i R B a := by
  obtain ⟨y,hy⟩ := (stages S hj).nonempty _ e.2.1
  intro a ha
  have p := cross x xt y hy
  have q := cross a ha y hy
  unfold Flip at *
  tauto

theorem active_cross (hi : i ≤ S.stepCount) (m : Ready S i R M) (ji : j ≤ i)
    (e : Fringes.Red G (S.partition j) T U) (tb : T ⊆ B)
    (b : B ∈ S.partition i) (flip : ∀ x ∈ T, Flip S i R B x)
    {x : α} (xt : x ∈ T) (s : Sends S i x B C)
    (a : Active S j T (fringe G S i B C) C M) : Mark M T ∧ Mark M U := by
  refine ⟨a.1,?_⟩
  by_cases tf : T ⊆ fringe G S i B C
  · exact a.2.2.2 tf U e
  obtain ⟨y,yt,yf⟩ := not_subset.mp tf
  obtain ⟨D,s',o'⟩ := sent hi b (tb yt) (flip _ yt)
  have cd : C ≠ D := fun h => yf (h.symm ▸ s'.2)
  rcases (m _ _ s'.1 o').2 j ji T e.1 y yt (tb yt) s'.2 with ⟨tg,_⟩|a'
  · exact False.elim (cd (Sends.unique hi (tb xt) s ⟨s'.1,tg xt⟩))
  obtain ⟨P,p,pc,mp⟩ := a.2.2.1
  obtain ⟨Q,q,qd,mq⟩ := a'.2.2.1
  have ne : P ≠ Q := by
    rintro rfl
    exact cd (ancestor_eq (stages S hi) s.1.1.2.1 s'.1.1.2.1
      ((stages S (ji.trans hi)).nonempty _ p.2.1) pc qd)
  rcases neighbor_cases a.2.1.le p q ne e with rfl|rfl <;> assumption

theorem flip_cross (hi : i ≤ S.stepCount) (m : Ready S i R M) (ji : j ≤ i)
    (e : Fringes.Red G (S.partition j) T U)
    (cross : ∀ x ∈ T, ∀ y ∈ U, ¬(x ∈ region S i R ↔ y ∈ region S i R))
    (tb : T ⊆ B) (uc : U ⊆ C) (b : B ∈ S.partition i) (c : C ∈ S.partition i)
    {x : α} (xt : x ∈ T) (f : Flip S i R B x) (bad : ¬(Mark M T ∧ Mark M U)) :
    Sends S i x B C ∧ ∀ y ∈ U, Flip S i R C y := by
  obtain ⟨D,s,o⟩ := sent hi b (tb xt) f
  rcases (m _ _ s.1 o).2 j ji T e.1 x xt (tb xt) s.2 with ⟨tf,h⟩|a
  · have side := fun {z} (hz : z ∈ fringe G S i B D) =>
      actual (R := R) hi s.1 (s.witness hi (tb xt)).1 hz
    rcases h U e with uf | ud
    · obtain ⟨y,hy⟩ := (stages S (ji.trans hi)).nonempty _ e.2.1
      exact False.elim (cross x xt y hy ((side s.2).trans (side (uf hy)).symm))
    obtain rfl : C = D := ancestor_eq (stages S hi) c s.1.1.2.1
      ((stages S (ji.trans hi)).nonempty _ e.2.1) uc ud
    exact ⟨s,fun y hy eq => cross x xt y hy ((side s.2).trans eq.symm)⟩
  exact False.elim (bad (active_cross hi m ji e tb b
    (flip_of_same (ji.trans hi) e cross xt f) xt s a))

theorem no_flip (hi : i ≤ S.stepCount) (m : Ready S i R M) (ji : j ≤ i)
    (e : Fringes.Red G (S.partition j) T U)
    (cross : ∀ x ∈ T, ∀ y ∈ U, ¬(x ∈ region S i R ↔ y ∈ region S i R))
    (tb : T ⊆ B) (uc : U ⊆ C) (b : B ∈ S.partition i) (c : C ∈ S.partition i)
    (bad : ¬(Mark M T ∧ Mark M U)) {x : α} (xt : x ∈ T) :
    x ∈ region S i R ↔ Linked G (S.partition i) R B := by
  by_contra f
  obtain ⟨s,all⟩ := flip_cross hi m ji e cross tb uc b c xt f bad
  obtain ⟨y,hy⟩ := (stages S (ji.trans hi)).nonempty _ e.2.1
  obtain ⟨q,_⟩ := flip_cross hi m ji (red_symm e) (fun u hu t ht w => cross t ht u hu w.symm)
    uc tb c b hy (all y hy) (fun h => bad h.symm)
  have yf := q.2
  rw [← fringe_symm S hi s.1] at yf
  exact s.1.1.2.2.1 ((stages S hi).unique b c ((s.witness hi (tb xt)).1 yf) (uc hy))

theorem crossing (hi : i ≤ S.stepCount) (m : Ready S i R M) (ji : j ≤ i)
    (e : Fringes.Red G (S.partition j) T U)
    (cross : ∀ x ∈ T, ∀ y ∈ U, ¬(x ∈ region S i R ↔ y ∈ region S i R)) :
    Mark M T ∧ Mark M U := by
  by_contra bad
  obtain ⟨B,b,tb⟩ := refines S ji hi e.1
  obtain ⟨C,c,uc⟩ := refines S ji hi e.2.1
  obtain ⟨x,xt⟩ := (stages S (ji.trans hi)).nonempty _ e.1
  obtain ⟨y,yu⟩ := (stages S (ji.trans hi)).nonempty _ e.2.1
  have l := no_flip hi m ji e cross tb uc b c bad xt
  have r := no_flip hi m ji (red_symm e) (fun u hu t ht w => cross t ht u hu w.symm)
    uc tb c b (fun h => bad h.symm) yu
  have opp : Opp S i R B C := fun eq => cross x xt y yu (l.trans (eq.trans r.symm))
  have ne : B ≠ C := by rintro rfl; exact opp Iff.rfl
  have red : Fringes.Red G (S.partition i) B C := ⟨b,c,ne,fun h => e.2.2.2 (homogeneous_sub h tb uc)⟩
  have sel : Selected G (S.partition i) B C := by
    by_contra ns
    have link : Linked G (S.partition i) B C := .single ⟨red,ns⟩
    exact opp ⟨fun h => h.trans link,fun h => h.trans (linked_symm link)⟩
  rcases (m _ _ sel opp).1 j ji T U e tb uc with marked|tf|uf
  · exact bad marked
  · have q : Receives G S i x C := ⟨B,b,tb xt,.inl ⟨sel,tf xt⟩⟩
    exact opp (l.symm.trans (receiver_region hi q))
  · have q : Receives G S i y B := ⟨C,c,uc yu,.inl ⟨selected_symm sel,fringe_symm S hi sel ▸ uf yu⟩⟩
    exact opp ((receiver_region hi q).symm.trans r)

end
end Lax715214Proofs.Aux
