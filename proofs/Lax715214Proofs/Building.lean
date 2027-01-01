import Lax715214Proofs.Chart

/-! Completeness of the table, with a separate allowance for intermediate
nodes in a binary refinement of a fork with at most five children. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}
variable {H : History E V} {F : Family} {b n m i j : ℕ}

def quota (L : Edges) (V : Vertices) (b : ℕ) := period b (labels L V).card
def dpSpace (E L : Edges) (V : Vertices) (F : Family) (b : ℕ) :=
  space E L V F (10 * quota L V b)

structure Built (H : History E V) (L : Edges) (F : Family) (b i j : ℕ)
    (X A : Vertices) (c : ℕ → Vertices → ℕ) (m : ℕ) : Prop where
  side : X ∈ F
  anchors : Anchors H X A
  size : A.card ≤ m * 444
  credits : ∀ k, Credit E (H.part k) X A (c k)
  duration : Changes ((2*m-1) * quota L V b) (script H L X A c)
  entry : (X,A,logbook H L X A c i j) ∈ chart E L V (H.part i) (dpSpace E L V F b)

def ReadyAt (H : History E V) (L : Edges) (F : Family) (b i j : ℕ) (X : Vertices) :=
  ∃ A, Built H L F b i j X A (defaultCredit H X A) 1

variable {c d : ℕ → Vertices → ℕ}

theorem fit_word (x : X ∈ F) (a : Anchors H X A) (ac : A.card ≤ m * 444)
    (k : ∀ l, Credit E (H.part l) X A (c l))
    (z : Changes ((2*m-1)*quota L V b) (script H L X A c)) (le : m ≤ 5) (i j : ℕ) :
    (X,A,logbook H L X A c i j) ∈ dpSpace E L V F b := by
  apply mem_space.mpr
  refine ⟨x,a.sub,by omega,pathWord_mem _ _ (fun l =>
    record_mem (H.parts l) (a.marked l) (k l) L) ?_ _ _⟩
  exact z.weaken (Nat.mul_le_mul_right _ (by omega))

theorem Built.word (u : Built H L F b i j X A c m) (l : m ≤ 5) (q : ℕ) :
    logbook H L X A c i q ∈ projectWords (dpSpace E L V F b) :=
  mem_projectWords (fit_word u.side u.anchors u.size u.credits u.duration l i q)

theorem ReadyAt.single (x : X ∈ F) (e : X.card = 1) (s : Shape H X) (sh : Covered E V b X)
    (L : Edges) (i j : ℕ) : ReadyAt H L F b i j X := by
  have a := Anchors.all H X
  have c := fun k => budget_ok (H.parts k) (H.width k) X X
  have dur : Changes ((2*1-1) * quota L V b) (script H L X X (defaultCredit H X X)) := by
    rw [show 2*1-1 = 1 by decide,one_mul]
    exact s.duration a (by omega) sh le_rfl
  have lim : X.card ≤ 1*444 := by omega
  refine ⟨X,x,a,lim,c,dur,chart_leaf (fit_word x a lim c dur (by decide) i j) ?_⟩
  apply pathWord_all
  intro l _
  have eq : restrict (H.part i) X = restrict (H.part (i+l)) X := by
    apply ((H.refines (Nat.le_add_right i l)).restrict X).equal
      ((H.parts i).project s.1) ((H.parts _).project s.1)
    have small : (restrict (H.part i) X).card ≤ 1 := by
      have u := (H.parts i).project s.1
      apply card_le_one.mpr
      intro A ha B hb
      obtain ⟨v,hv⟩ := u.ne ha
      obtain ⟨w,hw⟩ := u.ne hb
      have eq := card_le_one.mp e.le v (u.sub ha hv) w (u.sub hb hw)
      exact u.unique ha hb hv (eq.symm ▸ hw)
    obtain ⟨v,hv⟩ := card_pos.mp (e.symm ▸ Nat.zero_lt_one : 0 < X.card)
    obtain ⟨D,t,_⟩ := ((H.parts (i+l)).project s.1).cover hv
    exact small.trans (card_pos.mpr ⟨_,t⟩)
  exact ⟨e,by rw [eq]; exact record_inside E L (H.parts _) s.1 (a.marked _) _⟩

theorem Built.add (u : Built H L F b i j X A c m) (v : Built H L F b i j Y B d n)
    (pos : 1 ≤ m) (nz : 1 ≤ n) (le : m+n ≤ 5)
    (dis : Disjoint X Y) (side : X ∪ Y ∈ F) (cover : Covered E V b (X ∪ Y)) :
    Built H L F b i j (X ∪ Y) (A ∪ B) (pool A B c d) (m+n) := by
  have a := u.anchors.union v.anchors
  have ac : (A ∪ B).card ≤ (m+n)*444 := by
    rw [Nat.add_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add u.size v.size)
  have pay : ∀ l, Credit E (H.part l) (X ∪ Y) (A ∪ B) (pool A B c d l) :=
    fun l => (u.credits l).pool (v.credits l) (H.width l) (u.anchors.marked _)
      (v.anchors.marked _) dis (u.anchors.clean_at _) (v.anchors.clean_at _)
  have dur : Changes ((2*(m+n)-1)*quota L V b) (script H L (X ∪ Y) (A ∪ B) (pool A B c d)) := by
    have z := u.duration.add_script v.duration a (by omega) cover le_rfl
    rw [show 2*(m+n)-1 = (2*m-1)+(2*n-1)+1 by omega,Nat.succ_mul,Nat.add_mul]
    exact z
  have fit := fit_word side a ac pay dur le i
  exact ⟨side,a,ac,pay,dur,chart_add (fit j) dis u.entry v.entry
    (logbook_add cover.1 dis u.anchors v.anchors (fun k _ => u.word (by omega) k)
      (fun k _ => v.word (by omega) k) (fun k _ => mem_projectWords (fit k)))⟩

theorem Built.thin (u : Built H L F b i j X A c m) (le : m ≤ 5)
    (s : Shape H X) (sh : Covered E V b X) : ReadyAt H L F b i j X := by
  obtain ⟨B,ba,k,a⟩ := u.anchors.thin s
  have pay := fun l => budget_ok (H.parts l) (H.width l) X B
  have dur : Changes ((2*1-1) * quota L V b) (script H L X B (defaultCredit H X B)) := by
    rw [show 2*1-1 = 1 by decide,one_mul]
    exact s.duration a (by omega) sh le_rfl
  have fit := fit_word u.side a k pay dur (by decide : 1 ≤ 5) i
  exact ⟨B,u.side,a,k,pay,dur,chart_hide (fit j) ba u.entry
    (logbook_hide s.1 u.anchors.sub ba a u.credits (fun l _ => u.word le l)
      (fun l _ => mem_projectWords (fit l)))⟩

end
end Lax715214Proofs
