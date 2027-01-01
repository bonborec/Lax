import Lax715214Proofs.Duration

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}
variable {H : History E V} {b l m n : ℕ} {c d : ℕ → Vertices → ℕ}

def script (H : History E V) (L : Edges) (X A : Vertices) (c : ℕ → Vertices → ℕ) (i : ℕ) :=
  record E L V X A (H.part i) (c i)

def defaultCredit (H : History E V) (X A : Vertices) (i : ℕ) := budget E (H.part i) X A

def pool (A B : Vertices) (c d : ℕ → Vertices → ℕ) (i : ℕ) := pooled A B (c i) (d i)

def period (b l : ℕ) := quietLimit b l (2220+432)

theorem Shape.duration (s : Shape H X) (a : Anchors H X A) (ac : A.card ≤ 2220)
    (h : Covered E V b X) (ll : (labels L V).card ≤ l) :
    Changes (period b l) (script H L X A (defaultCredit H X A)) := by
  obtain ⟨xv,M,i,e⟩ := s
  exact (quiet_bound a h ll ((card_union_le _ _).trans (Nat.add_le_add ac e.size))).imp
    fun _ => e.same xv a

theorem script_room {i : ℕ} (u : script H L X A c i = script H L X A c (i+1))
    (k : K ∈ insert ∅ (restrict (H.part i) A)) : c i K = c (i+1) K := by
  have eq : restrict (H.part i) A = restrict (H.part (i+1)) A := congrArg Frame.keys u
  have t := congrArg (fun f => f.room K) u
  change (script H L X A c i).room K = (script H L X A c (i+1)).room K at t
  unfold script at t
  rw [record_room _ _ _ _ _ k,record_room _ _ _ _ _ (eq ▸ k)] at t
  exact t

theorem addr_down (Q : Family) (ab : A ⊆ B) (k : K ∈ insert ∅ (restrict Q B)) :
    K ∩ A ∈ insert ∅ (restrict Q A) := by
  by_cases n : (K ∩ A).Nonempty
  · have m : K ∈ restrict Q B := (mem_insert.mp k).resolve_left (by rintro rfl;simp at n)
    have z := restrict_part m n
    rw [restrict_restrict _ ab] at z
    exact mem_insert_of_mem z
  rw [not_nonempty_iff_eq_empty.mp n]
  exact mem_insert_self _ _

theorem Changes.add_script (u : Changes m (script H L X A c)) (v : Changes n (script H L Y B d))
    (a : Anchors H (X ∪ Y) (A ∪ B)) (ac : (A ∪ B).card ≤ 2220)
    (h : Covered E V b (X ∪ Y)) (ll : (labels L V).card ≤ l) :
    Changes (m+n+period b l) (script H L (X ∪ Y) (A ∪ B) (pool A B c d)) := by
  have z := quiet_bound a h ll (show (A ∪ B).card ≤ 2220+432 by omega)
  apply Almost.imp ((Almost.and u v).and z)
  rintro i ⟨⟨f,g⟩,s⟩
  apply s.record_eq Subset.rfl
  intro K k
  rw [pool,pool,pooled,pooled,script_room f (addr_down _ subset_union_left k),
    script_room g (addr_down _ subset_union_right k)]

end
end Lax715214Proofs
