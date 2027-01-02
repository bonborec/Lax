import Lax715214Proofs.BandTestCost

namespace Lax715214Proofs.Band

open Node Finset Lax528502Proofs.SequenceRelations BandwidthBudget Lax228581.TwinWidth
open scoped Classical

variable {N m : ℕ} [NeZero N] {D : Spec N} {r : ℕ → Rel (Vertex N)}

theorem first_change (P : ℕ → Prop) (a : ¬P 0) (b : P m) :
    ∃ i < m, ¬P i ∧ P (i+1) := by
  induction m with
  | zero => exact (a b).elim
  | succ m ih =>
    by_cases h : P m
    · obtain ⟨i,hi,t⟩ := ih h
      exact ⟨i,by omega,t⟩
    · exact ⟨m,by omega,h,b⟩

theorem Series.equiv (h : Series (Edge D) threshold r m) {i : ℕ} (hi : i ≤ m) :
    Equivalence (r i) := by
  induction i with
  | zero => rw [rel_ext h.starts]; exact ⟨Eq.refl,Eq.symm,Eq.trans⟩
  | succ i ih => exact join_eqv (h.steps i hi) (ih (by omega))

theorem Series.monotone (h : Series (Edge D) threshold r m) {i j : ℕ} (a : i ≤ j) (b : j ≤ m) :
    Ref (r i) (r j) := by
  induction j,a using Nat.le_induction with
  | base => exact fun _ _ e => e
  | succ j _ ih => exact (ih (by omega)).trans (join_ref (h.steps j b))

theorem Series.release_time (h : Series (Edge D) threshold r m) :
    ∃ k < m, Free (r k) ∧ Paired (r k) (terminal N) := by
  have a : Free (r 0) := fun _ _ e => ((h.starts _ _).mp e).symm
  have b : ¬Free (r m) := fun f =>
    (plain_sig (terminal N,false)) (seed N false,false) (f _ _ (h.ends _ _))
  obtain ⟨k,hk,p,q⟩ := first_change (fun i => ¬Free (r i)) (not_not_intro a) b
  exact ⟨k,hk,not_not.mp p,release (not_not.mp p) (h.equiv hk.le) (h.steps k hk)
    (h.degrees _ hk) q⟩

theorem Series.locked (h : Series (Edge D) threshold r m) {k : ℕ} (hk : k ≤ m)
    (f : Free (r k)) : Locked D (r k) ∧ CorrectPairs (r k) := by
  have l : Locked D (r k) := ⟨h.equiv hk,f,h.degrees _ hk⟩
  refine ⟨l,?_⟩
  clear l
  induction k with
  | zero =>
    intro s t e
    exact congrArg Prod.fst (Node.sig.inj ((h.starts _ _).mp e))
  | succ k ih =>
    have step := h.steps k hk
    have old : Free (r k) := fun _ _ e => f _ _ (join_ref step e)
    exact nonmate ⟨h.equiv hk,f,h.degrees _ hk⟩ (ih (by omega) old) step

/-- Look at the first event in a suffix of the layers. Its only possible
already-paired neighbor lies outside the suffix. This avoids assigning
any start time to unvisited layers. -/
theorem Series.layer_hit (h : Series (Edge D) threshold r m) {k : ℕ} (hk : k ≤ m)
    (f : Free (r k)) (endPair : Paired (r k) (terminal N))
    (i : Layer N) (non : (D.clause i).Nonempty) : ∃ l ∈ D.clause i, Hit (r k) l := by
  let P (j : ℕ) := ∃ x : Pos N, i.val ≤ x.1.val ∧ Paired (r j) x
  have a : ¬P 0 := by
    rintro ⟨x,_,e⟩
    have := (h.starts _ _).mp e
    simp at this
  have b : P k := ⟨terminal N,by change i.val ≤ (lastLayer N).val; have := last_val (N := N); omega,endPair⟩
  obtain ⟨j,hj,before,⟨x,hx,pair⟩⟩ := first_change P a b
  have le := h.monotone (show j+1 ≤ k from hj) hk
  obtain ⟨locked,shape⟩ := h.locked (le_trans hj hk) (fun _ _ g => f _ _ (le g))
  have test : Test D (r (j+1)) x := ⟨locked,shape,pair⟩
  have fresh : Fresh (r j) (r (j+1)) (sig (x,false)) (sig (x,true)) :=
    ⟨h.steps _ (lt_of_lt_of_le hj hk),pair,fun e => before ⟨x,hx,e⟩⟩
  have prior (y) (l : link x y) (p : Paired (r (j+1)) y) : y.1.val < i.val := by
    by_contra! e
    exact before ⟨y,e,fresh.outside (fun g => link_ne l (shape g)) p⟩
  have same : x.1 = i := by
    apply Fin.ext
    by_contra ne
    obtain ⟨y,my,p⟩ := test.prior (by omega)
    have l := in_nbr.mp my
    have := prior y l p
    rcases l with ⟨e,_⟩|⟨e,_⟩ <;> omega
  have no (y) (my : y ∈ next x) (p : Paired (r (j+1)) y) : False := by
    have w := in_next.mp my
    have := prior y (.inl w) p
    have := w.1
    omega
  rw [← same] at non ⊢
  obtain ⟨l,ml,e⟩ := test.clause no non
  exact ⟨l,ml,le e⟩

theorem sound (D : Spec N) (h : HasTwinWidthAtMost (graph D) threshold) : ∃ ρ, Sat D ρ := by
  obtain ⟨s⟩ := h
  let r (i : ℕ) := within (s.partition i)
  have series : Series (Edge D) threshold r s.stepCount := series_of _ s
  obtain ⟨k,hk,f,e⟩ := series.release_time
  have locked := (series.locked hk.le f).1
  let ρ (z : Var N) := decide (Chosen (r k) z true)
  refine ⟨ρ,fun i non => ?_⟩
  obtain ⟨l,m,hit⟩ := series.layer_hit hk.le f e i non
  refine ⟨l,m,?_⟩
  unfold Hit at hit
  cases b : l.2.2
  · rw [b] at hit
    exact decide_eq_false fun h => locked.leaves _ (locked.eq.trans (locked.eq.symm hit) h)
  · rw [b] at hit
    exact decide_eq_true hit

end Lax715214Proofs.Band
