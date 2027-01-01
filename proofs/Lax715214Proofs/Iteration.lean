import Lax715214Proofs.Can

namespace Lax715214Proofs
open Machine
open Classical
noncomputable section

variable {α β I : Type} [Pack α] [Pack β] {C : Context I} {n : I → ℕ}

abbrev Round (n : I → ℕ) := Σ i, Fin (n i)

def Context.round (C : Context I) (n : I → ℕ) (f : I → ℕ → α) : Context (Round n) :=
  C.extend Sigma.fst (fun a => enc (a.2.val, f a.1 a.2))

theorem Can.inRound {u : I → β} (h : Can C u) (n : I → ℕ) (f : I → ℕ → α) :
    Can (C.round n f) (fun a => u a.1) :=
  h.extend _ _

theorem Can.index (h : Can C n) (f : I → ℕ → α) :
    Can (C.round n f) (fun a => a.2.val) := by
  obtain ⟨p,hp⟩ := h.size
  exact ⟨⟨p,fun a => (Nat.add_le_add_right a.2.isLt.le 1).trans (hp a.1)⟩,
    Work.projLeft (g := fun a => enc (f a.1 a.2)) (Work.arg C Sigma.fst _)⟩

theorem Can.state {f : I → ℕ → α}
    (bd : ∃ p : Budget, ∀ i j, j ≤ n i → wt (f i j) ≤ p.atInput C i) :
    Can (C.round n f) (fun a => f a.1 a.2) := by
  obtain ⟨p,hp⟩ := bd
  exact ⟨⟨p,fun a => hp a.1 a.2 a.2.isLt.le⟩,
    Work.projRight (f := fun a : Round n => .num a.2.val)
      (Work.arg C Sigma.fst (fun a : Round n => enc (a.2.val,f a.1 a.2)))⟩

/-- Bounded iteration. The transition is required only on the actual
states of the iteration, with the original input still accessible. -/
theorem Can.iter (h : Can C n) (f : I → ℕ → α)
    (start : Can C (fun i => f i 0))
    (bd : ∃ p : Budget, ∀ i j, j ≤ n i → wt (f i j) ≤ p.atInput C i)
    (step : Can (C.round n f) (fun a => f a.1 (a.2.val+1))) :
    Can C (fun i => f i (n i)) := by
  let flag := fun i j => Tree.num (n i - j)
  let state := fun i j => Tree.pair (C.env i) (enc (j, f i j))
  have start' : Work C (fun i => .pair (flag i 0) (state i 0)) :=
    h.work.pair ((Work.env _).pair ((Can.lit C 0).pair start).work)
  let D : Context (Round n) := { C.pull Sigma.fst with
    env := fun a => .pair (flag a.1 a.2) (state a.1 a.2) }
  have arg : Work D (fun a => state a.1 a.2) :=
    Work.projRight (f := fun a => flag a.1 a.2) (Work.env _)
  have fwork : Work D (fun a => flag a.1 a.2) :=
    Work.projLeft (g := fun a => state a.1 a.2) (Work.env _)
  have env : Work D (fun a => C.env a.1) :=
    Work.projLeft (g := fun a => enc (a.2.val,f a.1 a.2)) arg
  have b : Bounded D (fun a => n a.1) := by
    obtain ⟨p,hp⟩ := h.bound
    exact ⟨p,fun a => hp a.1⟩
  have tick : Work D (fun a => flag a.1 (a.2.val+1)) :=
    (Work.op (a := fun a => n a.1 - a.2.val) (b := fun _ => 1)
      .sub fwork (.lit _ 1) (b.of_le (by intro a; simp [Op.fn]; omega))).congr
        (by intro a; simp [Op.fn,flag,Nat.sub_sub])
  have st : Work D (fun a => enc (a.2.val+1,f a.1 (a.2.val+1))) :=
    (((h.index f).add (.lit _ 1)).pair step).work.rebase id
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) arg
  have l := Work.loop n flag state h.bound start'
    (by intro i j hj; simp [flag]; omega) (by intro i; simp [flag]) (tick.pair (env.pair st))
  obtain ⟨p,hp⟩ := bd
  exact ⟨⟨p,fun i => hp i _ le_rfl⟩,
    Work.projRight (f := fun i => .num (n i))
      (Work.projRight (f := C.env) (g := fun i => enc (n i,f i (n i))) l)⟩

theorem Can.iterate {f : I → ℕ → α} (h : Can C n)
    (start : Can C (fun i => f i 0))
    (bd : ∃ p : Budget, ∀ i j, j ≤ n i → wt (f i j) ≤ p.atInput C i)
    (step : Can (C.round n f) (fun a => a.2.val) →
      Can (C.round n f) (fun a => f a.1 a.2) →
      Can (C.round n f) (fun a => f a.1 (a.2.val+1))) :
    Can C (fun i => f i (n i)) :=
  h.iter f start bd (step (h.index f) (Can.state bd))

end
end Lax715214Proofs
