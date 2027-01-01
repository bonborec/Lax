import Lax715214Proofs.Iteration

namespace Lax715214Proofs
open Machine
open Classical
noncomputable section

variable {α β γ I J : Type} [Pack α] [Pack β] [Pack γ]

def listCode : List α → Tree
  | [] => .num 0
  | a :: l => .pair (enc a) (listCode l)

instance : Pack (List α) := ⟨listCode⟩

@[simp] theorem wt_nil : wt ([] : List α) = 1 := rfl
@[simp] theorem wt_cons (a : α) (l : List α) : wt (a :: l) = wt a + wt l + 1 := rfl

theorem wt_append (l r : List α) : wt (l ++ r) + 1 = wt l + wt r := by
  induction l with
  | nil => simp;omega
  | cons a l ih => simp only [List.cons_append,wt_cons];omega

@[simp] theorem wt_reverse (l : List α) : wt l.reverse = wt l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons,wt_cons]
    have := wt_append l.reverse [a]
    rw [ih,wt_cons,wt_nil] at this
    omega

theorem wt_mem {l : List α} {x : α} (h : x ∈ l) : wt x ≤ wt l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [wt_cons]
    rcases List.mem_cons.mp h with rfl|hx
    · omega
    · have := ih hx; omega

theorem len_le_wt (l : List α) : l.length ≤ wt l := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.length_cons,wt_cons];omega

theorem wt_list_bound {l : List α} {b : ℕ} (h : ∀ a ∈ l, wt a ≤ b) :
    wt l ≤ l.length * (b+1)+1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih (fun x hx => h _ (.tail _ hx))
    have := h a (.head _)
    rw [List.length_cons,Nat.succ_mul,wt_cons]
    omega

theorem wt_of_suffix {l r : List α} (h : l <:+ r) : wt l ≤ wt r := by
  obtain ⟨s,rfl⟩ := h
  have := wt_append s l
  have hs : 1 ≤ wt s := by cases s <;> simp
  omega

variable {C : Context I} {D : Context J}
    {l r : I → List α} {f : I → α} {x : I → β}

theorem Can.nil (C : Context I) : Can C (fun _ => ([] : List α)) :=
  ⟨Bounded.lit C 1,.lit C 0⟩

theorem Can.cons (h : Can C f) (k : Can C l) : Can C (fun i => f i :: l i) :=
  (h.pair k).view (fun _ => rfl)

theorem Can.rebase (h : Can C x) (π : J → I)
    (param : ∀ j, C.par (π j) = D.par j) (size : ∀ j, C.size (π j) = D.size j)
    (tape : ∀ j, C.tape (π j) = D.tape j) (e : Work D (fun j => C.env (π j))) :
    Can D (fun j => x (π j)) := by
  refine ⟨?_,h.work.rebase π param size tape e⟩
  obtain ⟨p,hp⟩ := h.size
  exact ⟨p,fun j => by simpa only [Budget.atInput,param,size] using hp (π j)⟩

theorem Can.uncons (h : Can C (fun i => f i :: l i)) :
    Can C (fun i => (f i,l i)) :=
  h.view (fun _ => rfl)

theorem Can.listNonempty (h : Can C l) : Can C (fun i => l i ≠ []) := by
  apply Can.test h.work
  intro i
  cases l i <;> simp [show ∀ z : List α, enc z = listCode z from fun _ => rfl,listCode]

theorem Can.tail (h : Can C l) : Can C (fun i => (l i).tail) := by
  apply h.listNonempty.byCases
  · let π := (Subtype.val : {i // l i ≠ []} → I)
    have k : Can (C.pull π) (fun j => (l j.val).head j.property :: (l j.val).tail) :=
      (h.pull π).congr (by intro j; simp [π])
    exact k.uncons.snd
  · apply (Can.nil _).congr
    intro j
    rw [not_not.mp j.property]
    rfl

theorem Can.head (h : Can C l) (ne : ∀ i, l i ≠ []) : Can C (fun i => (l i).head (ne i)) :=
  (h.congr (g := fun i => (l i).head (ne i) :: (l i).tail) (by intro i; simp)).uncons.fst

/-- A position in one of the lists in the input family. -/
structure Cursor {α I : Type} (l : I → List α) where
  i : I
  pre : List α
  a : α
  rest : List α
  eq : l i = pre ++ a :: rest

def Context.scan (C : Context I) (l : I → List α) (z : I → List α → β) :
    Context (Cursor l) :=
  C.extend Cursor.i (fun j => enc (j.a,z j.i j.pre))

theorem Can.inScan (h : Can C x) (l : I → List α) (z : I → List α → γ) :
    Can (C.scan l z) (fun j => x j.i) := h.extend _ _

/-- Scan a list using a state computed from the prefix already read. -/
theorem Can.scan (h : Can C l) (z : I → List α → β)
    (init : Can C (fun i => z i []))
    (bd : ∃ p : Budget, ∀ i s, s <+: l i → wt (z i s) ≤ p.atInput C i)
    (step : Can (C.scan l z) Cursor.a →
      Can (C.scan l z) (fun j => z j.i j.pre) →
      Can (C.scan l z) (fun j => z j.i (j.pre ++ [j.a]))) :
    Can C (fun i => z i (l i)) := by
  obtain ⟨p,hp⟩ := h.size
  obtain ⟨q,hq⟩ := bd
  have arg : Can (C.scan l z) (fun j => (j.a,z j.i j.pre)) := by
    refine Can.arg C Cursor.i _ ⟨p+q+Budget.lit 1,fun j => ?_⟩
    have mem : j.a ∈ l j.i := by rw [j.eq]; simp
    exact Nat.add_le_add_right (Nat.add_le_add ((wt_mem mem).trans (hp _))
      (hq _ _ ⟨_,j.eq.symm⟩)) _
  let flag := fun i j => enc ((l i).drop j)
  let state := fun i j => Tree.pair (C.env i) (enc (z i ((l i).take j)))
  let len := fun i => (l i).length
  let D : Context (Round len) := { C.pull Sigma.fst with
    env := fun a => .pair (flag a.1 a.2) (state a.1 a.2) }
  let pos : Round len → Cursor l := fun j =>
    ⟨j.1,(l j.1).take j.2.val,(l j.1)[j.2.val]'j.2.isLt,(l j.1).drop (j.2.val+1),
     by rw [← List.drop_eq_getElem_cons j.2.isLt,List.take_append_drop]⟩
  have fl : Work D (fun a => .pair (enc (pos a).a) (enc (pos a).rest)) := by
    apply (Work.projLeft (f := fun a => flag a.1 a.2) (g := fun a => state a.1 a.2)
      (Work.env D)).congr
    intro j
    unfold flag
    rw [List.drop_eq_getElem_cons j.2.isLt]
    rfl
  have st : Work D (fun a => .pair (C.env (pos a).i) (enc (z (pos a).i (pos a).pre))) :=
    Work.projRight (f := fun a => flag a.1 a.2) (Work.env D)
  have sw := (step arg.fst arg.snd).work.rebase (D := D) pos (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (st.projLeft.pair (fl.projLeft.pair st.projRight))
  have body : Work D (fun j => .pair (flag j.1 (j.2.val+1)) (state j.1 (j.2.val+1))) := by
    apply (fl.projRight.pair (st.projLeft.pair sw)).congr
    intro j
    simp only [state,List.take_succ_eq_append_getElem j.2.isLt]
    rfl
  have loop := Work.loop len flag state (show Bounded C len from
    ⟨p,fun i => (len_le_wt _).trans (hp i)⟩)
    ((h.work.pair ((Work.env _).pair init.work)).congr (by intro i; simp [flag,state]))
    (by
      intro i j hj
      unfold flag
      rw [List.drop_eq_getElem_cons hj]
      exact Tree.noConfusion)
    (by intro i; simp [flag,len]; rfl) body
  refine ⟨⟨q,fun i => hq i _ (List.prefix_refl _)⟩,?_⟩
  apply (Work.projRight (f := C.env) (g := fun i => enc (z i ((l i).take (len i)))) loop).congr
  intro i
  simp [len]

end
end Lax715214Proofs
