import Lax715214Proofs.Bounds

namespace Lax715214Proofs
open Machine Budget

/-- Existence of one expression computing the specified values on all
inputs of a family. -/
def Work {I : Type} (C : Context I) (f : I → Tree) : Prop :=
  ∃ (s : Term) (p : Budget), ∀ i, ∃ t ≤ p.atInput C i, Eval (C.tape i) s (C.env i) (f i) t

variable {I J : Type} {C : Context I} {D : Context J}
    {f g : I → Tree} {a b : I → ℕ} {u : I → Prop}

theorem Work.congr (h : Work C f) (eq : ∀ i, f i = g i) : Work C g := funext eq ▸ h

theorem Work.env (C : Context I) : Work C C.env :=
  ⟨.skip,.lit 0,fun _ => ⟨0,le_rfl,.skip⟩⟩
theorem Work.lit (C : Context I) (n : ℕ) : Work C (fun _ => .num n) :=
  ⟨.lit n,.lit (n+1),fun _ => ⟨_,le_rfl,.lit⟩⟩

theorem Work.projLeft (h : Work C (fun i => .pair (f i) (g i))) : Work C f := by
  obtain ⟨s,p,k⟩ := h
  refine ⟨.seq s .left,p+Budget.lit 1,fun i => ?_⟩
  obtain ⟨t,ht,e⟩ := k i
  exact ⟨_,Nat.add_le_add_right ht _,e.seq .left⟩

theorem Work.projRight (h : Work C (fun i => .pair (f i) (g i))) : Work C g := by
  obtain ⟨s,p,k⟩ := h
  refine ⟨.seq s .right,p+Budget.lit 2,fun i => ?_⟩
  obtain ⟨t,ht,e⟩ := k i
  exact ⟨_,Nat.add_le_add_right ht _,e.seq .right⟩

theorem Work.pair (h : Work C f) (k : Work C g) : Work C (fun i => .pair (f i) (g i)) := by
  obtain ⟨s,p,hp⟩ := h
  obtain ⟨t,q,hq⟩ := k
  refine ⟨.both s t,p+q+Budget.lit 7,fun i => ?_⟩
  obtain ⟨a,ha,ea⟩ := hp i
  obtain ⟨b,hb,eb⟩ := hq i
  exact ⟨_,Nat.add_le_add_right (Nat.add_le_add ha hb) _,ea.both eb⟩

theorem Work.op (o : Op) (h : Work C (fun i => .num (a i))) (k : Work C (fun i => .num (b i)))
    (bd : Bounded C (fun i => o.fn (a i) (b i))) :
    Work C (fun i => .num (o.fn (a i) (b i))) := by
  obtain ⟨s,p,hp⟩ := h.pair k
  obtain ⟨q,hq⟩ := bd
  refine ⟨.seq s (.op o),p+(q+Budget.lit 4),fun i => ?_⟩
  obtain ⟨t,ht,e⟩ := hp i
  exact ⟨_,Nat.add_le_add ht (Nat.add_le_add_right (hq i) _),e.seq .op⟩

theorem Work.read (h : Work C (fun i => .num (a i)))
    (he : ∀ i, (C.tape i)[a i]?.getD 0 = b i) (bd : Bounded C b) :
    Work C (fun i => .num (b i)) := by
  obtain ⟨s,p,hp⟩ := h
  obtain ⟨q,hq⟩ := bd
  refine ⟨.seq s .read,p+(q+Budget.lit 1),fun i => ?_⟩
  obtain ⟨t,ht,e⟩ := hp i
  exact ⟨_,Nat.add_le_add ht (Nat.add_le_add_right (hq i) _),e.seq (.read (he i))⟩

/-- A computation in one context may be reused whenever its initial
environment can be formed with the same input and complexity parameters. -/
theorem Work.rebase (h : Work C f) (π : J → I)
    (param : ∀ j, C.par (π j) = D.par j) (size : ∀ j, C.size (π j) = D.size j)
    (tape : ∀ j, C.tape (π j) = D.tape j) (e : Work D (fun j => C.env (π j))) :
    Work D (fun j => f (π j)) := by
  obtain ⟨s,p,hp⟩ := h
  obtain ⟨t,q,hq⟩ := e
  refine ⟨.seq t s,q+p,fun j => ?_⟩
  obtain ⟨u,hu,eu⟩ := hq j
  obtain ⟨v,hv,ev⟩ := hp (π j)
  rw [tape] at ev
  simp only [Budget.atInput,param,size] at hv
  exact ⟨_,Nat.add_le_add hu hv,eu.seq ev⟩

theorem Work.pull (h : Work C f) (π : J → I) : Work (C.pull π) (fun j => f (π j)) :=
  h.rebase π (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (.env _)

theorem Work.extend (h : Work C f) (π : J → I) (v : J → Tree) :
    Work (C.extend π v) (fun j => f (π j)) :=
  h.rebase π (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (Work.projLeft (g := v) (.env _))

theorem Work.arg (C : Context I) (π : J → I) (v : J → Tree) :
    Work (C.extend π v) v :=
  Work.projRight (f := C.env ∘ π) (.env _)

theorem Work.branch {v : I → Tree} (h : Work C v) (test : ∀ i, v i ≠ .num 0 ↔ u i)
    (yes : Work (C.pull (Subtype.val : Subtype u → I)) (fun j => f j.val))
    (no : Work (C.pull (Subtype.val : {i // ¬ u i} → I)) (fun j => f j.val)) :
    Work C f := by
  obtain ⟨s,p,hp⟩ := h.pair (.env _)
  obtain ⟨t,q,hq⟩ := yes
  obtain ⟨d,r,hr⟩ := no
  refine ⟨.seq s (.branch t d),p+((q+r)+Budget.lit 5),fun i => ?_⟩
  obtain ⟨m,hm,em⟩ := hp i
  by_cases hu : u i
  · obtain ⟨l,hl,el⟩ := hq ⟨i,hu⟩
    exact ⟨_,Nat.add_le_add hm (Nat.add_le_add_right (hl.trans (Nat.le_add_right _ _)) _),
      em.seq (.pos ((test i).mpr hu) el)⟩
  · obtain ⟨l,hl,el⟩ := hr ⟨i,hu⟩
    have eq := not_not.mp (mt (test i).mp hu)
    simp only [eq] at em
    exact ⟨_,Nat.add_le_add hm (Nat.add_le_add_right (hl.trans (Nat.le_add_left _ _)) _),
      em.seq (.neg el)⟩

/-- The state includes a continuation flag. Only the states reached at
iterations strictly before termination are supplied to the body. -/
theorem Work.loop (len : I → ℕ) (flag state : I → ℕ → Tree)
    (bl : Bounded C len)
    (start : Work C (fun i => .pair (flag i 0) (state i 0)))
    (go : ∀ i j, j < len i → flag i j ≠ .num 0)
    (stop : ∀ i, flag i (len i) = .num 0)
    (body : Work
      ({ C.pull (Sigma.fst : (Σ i, Fin (len i)) → I) with
        env := fun ij => .pair (flag ij.1 ij.2) (state ij.1 ij.2) } : Context (Σ i, Fin (len i)))
      (fun ij => .pair (flag ij.1 (ij.2.val+1)) (state ij.1 (ij.2.val+1)))) :
    Work C (fun i => state i (len i)) := by
  obtain ⟨p,hp⟩ := bl
  obtain ⟨s,q,hq⟩ := start
  obtain ⟨t,r,hr⟩ := body
  refine ⟨.seq s (.loop t),q+(p*(r+Budget.lit 3)+Budget.lit 4),fun i => ?_⟩
  obtain ⟨m,hm,em⟩ := hq i
  have aux (n j : ℕ) (eq : j+n = len i) :
      ∃ l ≤ n * (r.atInput C i + 3) + 4,
        Eval (C.tape i) (.loop t) (.pair (flag i j) (state i j)) (state i (len i)) l := by
    induction n generalizing j with
    | zero =>
      simp only [Nat.add_zero] at eq
      rw [eq,stop]
      exact ⟨4,by simp,.stop⟩
    | succ n ih =>
      have lt : j < len i := by omega
      obtain ⟨a,ha,ea⟩ := hr ⟨i,⟨j,lt⟩⟩
      change a ≤ r.atInput C i at ha
      obtain ⟨b,hb,eb⟩ := ih (j+1) (by omega)
      refine ⟨_,?_,.next (go i j lt) ea eb⟩
      rw [Nat.succ_mul]
      omega
  obtain ⟨l,hl,el⟩ := aux (len i) 0 (Nat.zero_add _)
  exact ⟨_,Nat.add_le_add hm (hl.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hp i)) _)),
    em.seq el⟩

end Lax715214Proofs
