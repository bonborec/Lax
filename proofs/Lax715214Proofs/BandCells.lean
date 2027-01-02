import Lax715214Proofs.BandHalf

namespace Lax715214Proofs.Band

open Node Finset Lax528502Proofs.SequenceRelations BandwidthBudget
open scoped Classical

variable {N : ℕ} [NeZero N] {D : Spec N} {R : Rel (Vertex N)} {ρ : Var N → Bool}

def coreCell (i : ℕ) (v : Vertex N) := (site v).val = i ∧ Plain v

theorem cap_core (eq : Equivalence R) (i : ℕ) :
    Cap R (coreCell i) 1364 := by
  by_cases lt : i < N
  · let c : Cell N := ⟨i,lt⟩
    let s (a : Fin 4 × Point × Bool) : Vertex N := sig ((layer c a.1,a.2.1),a.2.2)
    let t (a : Bool × Bool × Option Bool) : Vertex N := tri (((c,a.1),a.2.1),a.2.2)
    have h := (cap_direct eq univ s).add (cap_direct eq univ t)
    simp only [card_univ,Fintype.card_prod,Fintype.card_fin,ZMod.card,Fintype.card_bool,
      Fintype.card_option,mem_univ,true_and] at h
    apply (h.weaken (l := 1364) (by decide)).sub
    rintro v ⟨a,p⟩
    have e : site v = c := Fin.ext a
    rcases plain_cases p with ⟨x,rfl⟩|⟨x,rfl⟩
    · change cell x.1.1 = c at e
      exact .inl ⟨(localLayer x.1.1,x.1.2,x.2),by simp [s,← e]⟩
    · change x.1.1.1 = c at e
      exact .inr ⟨(x.1.1.2,x.1.2,x.2),by simp [t,← e]⟩
  · exact cap_empty fun v h => lt (h.1 ▸ (site v).isLt)

def bundled (ρ : Var N → Bool) := tags Prod.fst (key ρ) (fun a => groupRail a.1.1)

theorem bundled_site (ρ : Var N → Bool) : Ref (bundled ρ) (By site) := by
  intro u v e
  cases u <;> cases v <;> simp only [bundled,tags,By,label,Node.sig.injEq,Node.tri.injEq,
    Node.gd.injEq,reduceCtorEq] at e
  · simp [By,site,rail,location,e]
  · simp [By,site,rail,key_fst e]
  · simp [By,site,rail,e]

theorem cap_cell (eq : Equivalence R) (le : Ref (bundled ρ) R) (i : ℕ) :
    Cap R (fun v => (site v).val = i) 1366 := by
  have b : Cap R (fun v => ∃ a : Guard N, (groupRail a.1.1).1.val = i ∧ v = gd a) 2 := by
    rw [← Fintype.card_bool,← card_univ]
    apply cap_index univ (fun a : Guard N => (groupRail a.1.1).2) gd
      (fun a => (groupRail a.1.1).1.val = i) (fun _ _ => mem_univ _)
    intro a b ha hb e
    exact le (congrArg Node.gd (Prod.ext (Fin.ext (ha.trans hb.symm)) e))
  apply ((cap_core eq i).add b).sub
  rintro (s|t|a) h
  · exact .inl ⟨h,plain_sig _⟩
  · exact .inl ⟨h,plain_tri _⟩
  · exact .inr ⟨_,h,rfl⟩

def closeCells (n i j : ℕ) := Nat.dist i j ≤ 1 ∨ i+n = j ∨ j+n = i

theorem close_comm {n i j : ℕ} (h : closeCells n i j) : closeCells n j i :=
  h.imp (fun e => by rw [Nat.dist_comm]; exact e) Or.symm

theorem edge_cell {u v : Vertex N} (h : Edge D u v) :
    closeCells D.cols (site u).val (site v).val := by
  have te (s : Signal N) (t : Triple N) (e : testEdge D s t) :
      closeCells D.cols (site (sig s)).val (site (tri t)).val := by
    obtain ⟨l,m,_,d⟩ := e
    have r := D.near _ _ m
    simp only [site,rail,location,closeCells,Nat.dist,d.1]
    unfold relevant at r
    omega
  have pa (a : Guard N) (v : Vertex N) (e : attached D a v) :
      closeCells D.cols (site (gd a)).val (site v).val := by
    left; rw [attached_cell e,Nat.dist_self]; decide
  cases u <;> cases v
  · exact .inl (link_near h.1)
  · exact te _ _ h
  · exact close_comm (pa _ _ h)
  · exact close_comm (te _ _ h)
  · contradiction
  · exact close_comm (pa _ _ h)
  · exact pa _ _ h
  · exact pa _ _ h
  · exact .inl (close_cell (guard_close h))

def vicinity (n i : ℕ) : Finset ℕ := {i,i-1,i+1,i-n,i+n}

theorem vicinity_card (n i : ℕ) : (vicinity n i).card ≤ 5 :=
  (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
    (Nat.succ_le_succ ((card_insert_le ..).trans (Nat.succ_le_succ card_le_two)))))

theorem in_vicinity {n i j : ℕ} (h : closeCells n i j) : j ∈ vicinity n i := by
  simp only [closeCells,Nat.dist,vicinity,mem_insert,mem_singleton] at *
  omega

theorem cell_run (D : Spec N) (ρ : Var N → Bool) :
    Run (Edge D) threshold (bundled ρ) (By site) := by
  apply run_between (tags_eqv ..) (by_equiv _) (bundled_site ρ)
  intro r eq low high v
  let s := vicinity D.cols (site v).val
  have b : Cap r (fun w => (site w).val ∈ s) (s.card * 1366) :=
    cap_fin s (fun i w => (site w).val = i) (fun i _ => cap_cell eq low i) (fun _ m => ⟨_,m,rfl⟩)
  have size : s.card ≤ 5 := vicinity_card ..
  apply (b.weaken (l := threshold) (by unfold threshold; omega)).support eq
  intro x y e adj
  have same : site v = site x := high e
  exact in_vicinity (same.symm ▸ edge_cell adj)

end Lax715214Proofs.Band
