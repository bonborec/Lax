import Lax715214Proofs.Lists

namespace Lax715214Proofs
open Machine
open Classical
noncomputable section

variable {α β γ I J : Type} [Pack α] [Pack β] [Pack γ] {C : Context I}
    {l r : I → List α} {n : I → ℕ} {a : I → α} {f : I → α → β}

theorem Can.length (h : Can C l) : Can C (fun i => (l i).length) := by
  refine h.scan (fun _ s => s.length) (.lit _ 0) ?_ ?_
  · obtain ⟨p,hp⟩ := h.size
    exact ⟨p+Budget.lit 1,fun i s hs => Nat.add_le_add_right
      (hs.length_le.trans ((len_le_wt _).trans (hp _))) 1⟩
  · intro _ ih
    exact (ih.add (.lit _ 1)).congr (by simp)

theorem Can.drop (h : Can C l) (k : Can C n) : Can C (fun i => (l i).drop (n i)) := by
  refine k.iterate (f := fun i j => (l i).drop j) (h.congr (by simp)) ?_ ?_
  · obtain ⟨p,hp⟩ := h.size
    exact ⟨p,fun i _ _ => (wt_of_suffix (List.drop_suffix _ _)).trans (hp i)⟩
  · intro _ ih
    apply ih.tail.congr
    intro j
    rw [List.tail_drop]

theorem Can.reverse (h : Can C l) : Can C (fun i => (l i).reverse) := by
  refine h.scan (fun _ s => s.reverse) (.nil _) ?_ ?_
  · obtain ⟨p,hp⟩ := h.size
    refine ⟨p,fun i s hs => ?_⟩
    rw [wt_reverse,← wt_reverse s]
    exact (wt_of_suffix hs.reverse).trans (by rw [wt_reverse]; exact hp i)
  · intro x ih
    exact (x.cons ih).congr (by simp)

def tailAt (l : I → List α) (i : I) (j : ℕ) := (l i).drop ((l i).length - j)
def Context.right (C : Context I) (l : I → List α) (z : I → List α → β) :=
  C.round (fun i => (l i).length) (fun i j => z i (tailAt l i j))
abbrev Back (l : I → List α) := Round (fun i => (l i).length)

def Back.value {α I : Type} {l : I → List α} (j : Back l) :=
  (l j.1)[(l j.1).length-1-j.2.val]'(by have : j.2.val < (l j.1).length := j.2.isLt; omega)

theorem Back.decomp {α I : Type} {l : I → List α} (j : Back l) :
    tailAt l j.1 (j.2.val+1) = Back.value (l := l) j :: tailAt l j.1 j.2.val := by
  have : j.2.val < (l j.1).length := j.2.isLt
  have e : (l j.1).length - (j.2.val+1) = (l j.1).length-1-j.2.val := by omega
  unfold tailAt value
  rw [e,List.drop_eq_getElem_cons (by omega : (l j.1).length-1-j.2.val < (l j.1).length)]
  rw [show (l j.1).length-1-j.2.val+1 = (l j.1).length - j.2.val by omega]

theorem Back.mem {α I : Type} {l : I → List α} (j : Back l) : j.value ∈ l j.1 :=
  List.getElem_mem _

omit [Pack α] in
theorem Can.inRight {x : I → γ} (h : Can C x) (l : I → List α) (z : I → List α → β) :
    Can (C.right l z) (fun j => x j.1) :=
  h.inRound _ _

/-- Suffix recursion allows the transition to inspect the tail as well
as the result on the tail. -/
theorem Can.suffix (h : Can C l) (z : I → List α → β)
    (init : Can C (fun i => z i []))
    (bd : ∃ p : Budget, ∀ i s, s <:+ l i → wt (z i s) ≤ p.atInput C i)
    (step : Can (C.right l z) (Back.value (l := l)) →
      Can (C.right l z) (fun j => tailAt l j.1 j.2.val) →
      Can (C.right l z) (fun j => z j.1 (tailAt l j.1 j.2.val)) →
      Can (C.right l z) (fun j => z j.1 (Back.value (l := l) j :: tailAt l j.1 j.2.val))) :
    Can C (fun i => z i (l i)) := by
  have start : Can C (fun i => z i (tailAt l i 0)) := init.congr (by simp [tailAt])
  obtain ⟨p,hp⟩ := bd
  refine (h.length.iterate (f := fun i j => z i (tailAt l i j))
    start ⟨p,fun i j _ => hp i _ (List.drop_suffix _ _)⟩ ?_).congr (by simp [tailAt])
  intro index ih
  have a := h.inRight l z
  have d := a.drop (a.length.sub (index.add (.lit _ 1)))
  have d' : Can (C.right l z) (fun j => Back.value (l := l) j :: tailAt l j.1 j.2.val) :=
    d.congr Back.decomp
  exact (step d'.uncons.fst d'.uncons.snd ih).congr (by intro j; rw [Back.decomp])

theorem Can.append (h : Can C l) (k : Can C r) : Can C (fun i => l i ++ r i) := by
  refine h.suffix (fun i s => s ++ r i) k ?_ (fun ha _ ih => ha.cons ih)
  obtain ⟨p,hp⟩ := (h.size.add k.size)
  refine ⟨p,fun i s hs => ?_⟩
  apply le_trans _ (hp i)
  change wt (s ++ r i) ≤ wt (l i) + wt (r i)
  have := wt_append s (r i)
  have := wt_of_suffix hs
  omega

abbrev Item {I α : Type} (l : I → List α) := Σ i, {x // x ∈ l i}
def Context.items (C : Context I) (l : I → List α) : Context (Item l) :=
  C.extend Sigma.fst (fun j => enc j.2.val)

theorem Can.item (h : Can C l) : Can (C.items l) (fun j => j.2.val) := by
  obtain ⟨p,hp⟩ := h.size
  exact Can.arg C Sigma.fst _ ⟨p,fun j => (wt_mem j.2.property).trans (hp j.1)⟩

theorem Can.inItems {x : I → β} (h : Can C x) (l : I → List α) :
    Can (C.items l) (fun j => x j.1) := h.extend _ _

theorem Can.withItem {D : Context J} (h : Can (C.items l) (fun j => f j.1 j.2.val))
    (π : J → I) (x : J → α) (hx : Can D x)
    (hm : ∀ j, x j ∈ l (π j)) (he : Work D (fun j => C.env (π j)))
    (hp : ∀ j, C.par (π j) = D.par j := by intros; rfl)
    (hn : ∀ j, C.size (π j) = D.size j := by intros; rfl)
    (ht : ∀ j, C.tape (π j) = D.tape j := by intros; rfl) :
    Can D (fun j => f (π j) (x j)) :=
  h.rebase (fun j => ⟨π j,x j,hm j⟩) hp hn ht (he.pair hx.work)

theorem Can.map (h : Can C l) (k : Can (C.items l) (fun j => f j.1 j.2.val)) :
    Can C (fun i => (l i).map (f i)) := by
  refine h.suffix (fun i s => s.map (f i)) (.nil _) ?_ ?_
  · obtain ⟨p,hp⟩ := h.length.bound
    obtain ⟨q,hq⟩ := k.size
    refine ⟨p * (q+Budget.lit 1)+Budget.lit 1,fun i s hs => ?_⟩
    apply (wt_list_bound (b := q.atInput C i) ?_).trans
    · rw [List.length_map]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hs.length_le.trans (hp i))) _
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact hq ⟨i,y,hs.subset hy⟩
  · intro ha _ ih
    apply Can.cons _ ih
    exact k.withItem Sigma.fst _ ha (fun j => Back.mem (l := l) j) ((Work.env C).extend _ _)

end
end Lax715214Proofs
