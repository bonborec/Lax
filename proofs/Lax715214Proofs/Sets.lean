import Lax715214Proofs.Canonical
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Prod

namespace Lax715214Proofs
open Machine
open Classical
noncomputable section

variable {α β γ I J : Type} [Pack α] [Ranked α] [Pack β] [Ranked β] [Pack γ]
    {C : Context I} {D : Context J}
    {s t : I → Finset α} {x : I → α} {p : I → α → Prop}

omit [Ranked α] in
theorem wt_flatten (l : List (List α)) : wt l.flatten ≤ wt l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.flatten_cons,wt_cons]
    have := wt_append a l.flatten
    omega

omit [Ranked α] in
theorem Can.flatten {l : I → List (List α)} (h : Can C l) : Can C (fun i => (l i).flatten) := by
  refine h.suffix (fun _ s => s.flatten) (.nil _) ?_ ?_
  · obtain ⟨p,hp⟩ := h.size
    exact ⟨p,fun i r hr => (wt_flatten _).trans ((wt_of_suffix hr).trans (hp i))⟩
  · intro a _ ih
    exact (a.append ih).congr (by simp)

abbrev Member {I α : Type} (s : I → Finset α) := Σ i, {x // x ∈ s i}
def Context.bind (C : Context I) (s : I → Finset α) : Context (Member s) :=
  C.extend Sigma.fst (fun j => enc j.2.val)

theorem Can.member (h : Can C s) : Can (C.bind s) (fun j => j.2.val) := by
  obtain ⟨p,hp⟩ := h.size
  exact Can.arg C Sigma.fst _ ⟨p,fun j => (wt_of_mem j.2.property).trans (hp j.1)⟩

omit [Ranked α] in
theorem Can.lift {x : I → γ} (h : Can C x) (s : I → Finset α) :
    Can (C.bind s) (fun j => x j.1) := h.extend _ _

omit [Ranked β] in
theorem Can.onElems {f : I → α → β} (h : Can (C.bind s) (fun j => f j.1 j.2.val)) :
    Can (C.items (fun i => Lax715214Proofs.elems (s i))) (fun j => f j.1 j.2.val) :=
  h.rebase (D := C.items (fun i => Lax715214Proofs.elems (s i))) (fun j => ⟨j.1,j.2.val,mem_elems.mp j.2.property⟩)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (Work.env _)

theorem Can.image [DecidableEq β] {f : I → α → β}
    (h : Can C s) (k : Can (C.bind s) (fun j => f j.1 j.2.val)) :
    Can C (fun i => (s i).image (f i)) := by
  apply (h.elems.map k.onElems).toFinset.congr
  intro i
  ext
  simp

theorem Can.biUnion [DecidableEq β] {f : I → α → Finset β}
    (h : Can C s) (k : Can (C.bind s) (fun j => f j.1 j.2.val)) :
    Can C (fun i => (s i).biUnion (f i)) := by
  apply (h.elems.map (f := fun i a => Lax715214Proofs.elems (f i a))
    (Can.onElems (f := fun i a => Lax715214Proofs.elems (f i a)) k.elems)).flatten.toFinset.congr
  intro i
  ext
  simp

theorem Can.filter [∀ i, DecidablePred (p i)]
    (h : Can C s) (k : Can (C.bind s) (fun j => p j.1 j.2.val)) :
    Can C (fun i => (s i).filter (p i)) := by
  apply (h.biUnion (f := fun i a => if p i a then {a} else ∅)
    (k.ite h.member.singleton (.empty _))).congr
  intro i
  ext x
  simp only [Finset.mem_biUnion,Finset.mem_filter]
  constructor
  · rintro ⟨a,ha,hm⟩
    split at hm
    · simp at hm
      subst a
      exact ⟨ha,by assumption⟩
    · simp at hm
  · exact fun ⟨hx,hp⟩ => ⟨x,hx,by simp [hp]⟩

theorem Can.nonempty (h : Can C s) : Can C (fun i => (s i).Nonempty) :=
  ((Can.lit C 0).lt h.card).iff (fun _ => Finset.card_pos)

theorem Can.ex (h : Can C s) (k : Can (C.bind s) (fun j => p j.1 j.2.val)) :
    Can C (fun i => ∃ a ∈ s i, p i a) :=
  (h.filter k).nonempty.iff (by simp [Finset.Nonempty])

theorem Can.all (h : Can C s) (k : Can (C.bind s) (fun j => p j.1 j.2.val)) :
    Can C (fun i => ∀ a ∈ s i, p i a) :=
  (h.ex (p := fun i a => ¬p i a) k.not).not.iff (by simp)

theorem Can.subset (h : Can C s) (k : Can C t) : Can C (fun i => s i ⊆ t i) :=
  h.all (p := fun i a => a ∈ t i) (h.member.mem (k.lift s))

theorem Can.disjoint (h : Can C s) (k : Can C t) : Can C (fun i => Disjoint (s i) (t i)) :=
  (h.all (p := fun i a => a ∉ t i) (h.member.mem (k.lift s)).not).iff
    (by intro i; simp [Finset.disjoint_left])

theorem Can.inter [DecidableEq α] (h : Can C s) (k : Can C t) :
    Can C (fun i => s i ∩ t i) :=
  (h.filter (p := fun i a => a ∈ t i) (h.member.mem (k.lift s))).congr (by
    intro i; ext; simp)

theorem Can.sdiff [DecidableEq α] (h : Can C s) (k : Can C t) :
    Can C (fun i => s i \ t i) :=
  (h.filter (p := fun i a => a ∉ t i) (h.member.mem (k.lift s)).not).congr (by
    intro i; ext; simp)

theorem Can.union [DecidableEq α] (h : Can C s) (k : Can C t) :
    Can C (fun i => s i ∪ t i) :=
  (h.elems.append k.elems).toFinset.congr (by intro i; ext; simp)

theorem Can.erase [DecidableEq α] (h : Can C s) (k : Can C x) :
    Can C (fun i => (s i).erase (x i)) :=
  (h.sdiff k.singleton).congr (by intro i; ext; simp [and_comm])

theorem Can.product {r : I → Finset β} (h : Can C s) (k : Can C r) :
    Can C (fun i => s i ×ˢ r i) := by
  let f := fun (i : I) (x : α) => (r i).image (fun y => (x,y))
  apply (h.biUnion (f := f) ((k.lift s).image (f := fun j y => (j.2.val,y))
    ((h.member.lift _).pair (k.lift s).member))).congr
  intro i
  ext ⟨a,b⟩
  simp [f]

theorem Can.range {n : I → ℕ} (h : Can C n) : Can C (fun i => Finset.range (n i)) := by
  refine h.iterate (f := fun _ j => Finset.range j) ((Can.empty _).congr (by simp)) ?_ ?_
  · obtain ⟨p,hp⟩ := h.bound
    refine ⟨p * (p+Budget.lit 1)+Budget.lit 1,fun i j hj => ?_⟩
    apply (wt_set_bound (b := p.atInput C i) ?_).trans
    · rw [Finset.card_range]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hj.trans (hp i))) _
    intro a ha
    exact (Finset.mem_range.mp ha).trans_le (hj.trans (hp _))
  · intro j ih
    exact (j.insert ih).congr (by simp [Finset.range_add_one])

end
end Lax715214Proofs
