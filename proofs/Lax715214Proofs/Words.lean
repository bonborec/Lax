import Lax715214Proofs.Alphabet

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {α I : Type} [DecidableEq α]

def words (s : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n+1 => insert [] ((s ×ˢ words s n).image (fun t => t.1 :: t.2))

theorem mem_words {s : Finset α} {l : List α} {n : ℕ} :
    l ∈ words s n ↔ l.length ≤ n ∧ ∀ x ∈ l, x ∈ s := by
  induction n generalizing l with
  | zero => cases l <;> simp [words]
  | succ n ih =>
    cases l with
    | nil => simp [words]
    | cons a t =>
      simp only [words,mem_insert,List.cons_ne_nil,false_or,mem_image,Prod.exists,mem_product,
        List.cons.injEq,ih,List.length_cons,Nat.succ_le_succ_iff,List.forall_mem_cons]
      constructor
      · rintro ⟨x,u,⟨h,k,b⟩,rfl,rfl⟩
        exact ⟨k,h,b⟩
      · exact fun ⟨k,h,b⟩ => ⟨a,t,⟨h,k,b⟩,rfl,rfl⟩

theorem words_card (s : Finset α) (n : ℕ) : (words s n).card ≤ (s.card+1)^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,pow_succ,Nat.mul_comm _ (s.card+1),Nat.add_mul,one_mul]
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add _ (Nat.one_le_pow _ _ (by omega))
    apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul_left _ ih

variable [Pack α] [Ranked α] {C : Context I} {s : I → Finset α} {n : I → ℕ}

theorem Can.words (cs : Can C s) (cn : Can C n) (k : Small C (fun i => (s i).card))
    (l : Small C n) : Can C (fun i => words (s i) (n i)) := by
  refine cn.iterate (f := fun i j => Lax715214Proofs.words (s i) j)
    ((Can.nil C).singleton.congr (by simp [Lax715214Proofs.words])) ?_ ?_
  · obtain ⟨p,hp⟩ := cs.size
    obtain ⟨q,hq⟩ := ((k.add (.lit _ 1)).pow l).bounded
    obtain ⟨r,hr⟩ := cn.bound
    refine ⟨q*(r*(p+Budget.lit 1)+Budget.lit 1+Budget.lit 1)+Budget.lit 1,fun i j hj => ?_⟩
    refine (wt_set_bound (b := r.atInput C i * (p.atInput C i+1)+1) ?_).trans ?_
    · intro t h
      obtain ⟨ht,mem⟩ := mem_words.mp h
      exact (wt_list_bound (fun x hx => (wt_of_mem (mem x hx)).trans (hp i))).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (ht.trans (hj.trans (hr _)))) _)
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ ((words_card _ _).trans
      ((Nat.pow_le_pow_right (by omega) hj).trans (hq _)))) _
  intro _ ih
  have t := cs.inRound n (fun i j => Lax715214Proofs.words (s i) j)
  simp only [Lax715214Proofs.words]
  fpt

end
end Lax715214Proofs
