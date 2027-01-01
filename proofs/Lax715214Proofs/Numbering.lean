import Lax715214Proofs.Histories
import Lax228581.TwinWidth

namespace Lax715214Proofs
open Finset Lax228581.TwinWidth

variable {α : Type} {E : Edges} {G : SimpleGraph α} {e : α ↪ ℕ}

def Numbers (E : Edges) (G : SimpleGraph α) (e : α ↪ ℕ) :=
  ∀ x y, Adj E (e x) (e y) ↔ G.Adj x y

def number (e : α ↪ ℕ) (P : Finset (Finset α)) : Family :=
  P.map (mapEmbedding e).toEmbedding

@[simp] theorem number_card (e : α ↪ ℕ) (P : Finset (Finset α)) :
    (number e P).card = P.card := card_map _

theorem mem_number {T : Vertices} {P : Finset (Finset α)} :
    T ∈ number e P ↔ ∃ A ∈ P, A.map e = T := mem_map

@[simp] theorem number_mem {P : Finset (Finset α)} {A : Finset α} :
    A.map e ∈ number e P ↔ A ∈ P :=
  mem_map' (mapEmbedding e).toEmbedding

theorem number_inj (e : α ↪ ℕ) : Function.Injective (number e) :=
  map_injective _

theorem Numbers.red (h : Numbers E G e) (A B : Finset α) :
    Red E (A.map e) (B.map e) ↔ ¬ Homogeneous G A B := by
  unfold Numbers at h
  rw [red_iff]
  simp [Homogeneous,h,not_or]

theorem Numbers.count (h : Numbers E G e) (P : Finset (Finset α)) (A : Finset α) :
    (redSet E (number e P) (A.map e)).card = redDegree G P A := by
  classical
  let T := P.filter fun B => B ≠ A ∧ ¬ Homogeneous G A B
  have eq : redSet E (number e P) (A.map e) = number e T := by
    ext B
    by_cases b : B ∈ number e P
    · obtain ⟨B,hb,rfl⟩ := mem_number.mp b
      simp [T,h.red,hb]
    · have nb : B ∉ number e T := by
        intro m
        obtain ⟨X,hx,rfl⟩ := mem_number.mp m
        exact b (number_mem.mpr (mem_filter.mp hx).1)
      simp [b,nb]
  have te : {B | B ∈ P ∧ B ≠ A ∧ ¬ Homogeneous G A B} = (T : Set (Finset α)) := by
    ext B; simp [T]
  rw [eq,number_card,redDegree,te,Set.ncard_coe_finset]

variable [DecidableEq α]

theorem number_merge (e : α ↪ ℕ) (P : Finset (Finset α)) (A B : Finset α) :
    number e (insert (A ∪ B) ((P.erase A).erase B)) =
      merge (number e P) (A.map e) (B.map e) := by
  unfold number merge
  rw [map_insert,map_erase,map_erase]
  change insert ((A ∪ B).map e) _ = _
  rw [map_union]
  rfl

variable [Fintype α]

theorem number_singletons (e : α ↪ ℕ) :
    number e (singletonPartition α) = singles (univ.map e) := by
  ext T
  simp [mem_number,singletonPartition,singles]

theorem Numbers.accept (h : Numbers E G e) (s : HasTwinWidthAtMost G 2) :
    Accept E (univ.map e) := by
  obtain ⟨S⟩ := s
  have ok (i) (hi : i ≤ S.stepCount) : Width E (number e (S.partition i)) := by
    intro T ht
    obtain ⟨A,a,rfl⟩ := mem_number.mp ht
    rw [h.count]
    exact S.redDegree_le i hi a
  have reach (i) (hi : i ≤ S.stepCount) :
      Reach E (singles (univ.map e)) (number e (S.partition i)) := by
    induction i with
    | zero =>
      rw [S.starts,number_singletons]
      exact .start (width_singles _ _)
    | succ i ih =>
      refine (ih (by omega)).snoc ?_ (ok _ hi)
      obtain ⟨A,a,B,b,ne,eq⟩ := S.step_merges i hi
      exact ⟨_,number_mem.mpr a,_,number_mem.mpr b,mt map_inj.mp ne,by rw [eq,number_merge]⟩
  exact ⟨_,reach S.stepCount le_rfl,by rw [number_card]; exact S.ends⟩

theorem Numbers.sequence (h : Numbers E G e)
    (H : History E (univ.map e)) (full : H.Full) :
    ∃ S : PartitionSequence G 2, S.stepCount = H.len ∧ ∀ i, number e (S.partition i) = H.part i := by
  have cover (i) : ∃ P, number e P = H.part i := by
    induction i with
    | zero => exact ⟨_,by rw [H.init,number_singletons]⟩
    | succ i ih =>
      obtain ⟨P,hP⟩ := ih
      rcases H.move i with eq|⟨A,a,B,b,ne,eq⟩
      · exact ⟨P,hP.trans eq⟩
      rw [← hP] at a b eq
      obtain ⟨A,_,rfl⟩ := mem_number.mp a
      obtain ⟨B,_,rfl⟩ := mem_number.mp b
      exact ⟨_,(number_merge e P A B).trans eq.symm⟩
  choose P hp using cover
  have steps (i : ℕ) (hi : i < H.len) : ∃ A ∈ P i, ∃ B ∈ P i, A ≠ B ∧
      P (i+1) = insert (A ∪ B) (((P i).erase A).erase B) := by
    obtain ⟨A,a,B,b,ne,eq⟩ := H.step i hi
    rw [← hp] at a b eq
    obtain ⟨A,ha,rfl⟩ := mem_number.mp a
    obtain ⟨B,hb,rfl⟩ := mem_number.mp b
    refine ⟨A,ha,B,hb,mt (congrArg (map e)) ne,number_inj e ?_⟩
    rw [number_merge,eq,hp]
  refine ⟨⟨H.len,P,number_inj e ?_,?_,steps,?_⟩,rfl,hp⟩
  · rw [hp,H.init,number_singletons]
  · rw [← number_card e,hp]
    exact full
  · intro i _ A a
    rw [← h.count,hp]
    exact H.width _ ((hp i) ▸ number_mem.mpr a)

theorem Numbers.iff (h : Numbers E G e) :
    Accept E (univ.map e) ↔ HasTwinWidthAtMost G 2 := by
  refine ⟨fun a => ?_,h.accept⟩
  obtain ⟨H,full⟩ := a.history
  obtain ⟨S,_⟩ := h.sequence H full
  exact ⟨S⟩

def graphOn (E : Edges) (V : Vertices) : SimpleGraph (↥V) where
  Adj u v := Adj E u.val v.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def subNumber (V : Vertices) : (↥V) ↪ ℕ := Function.Embedding.subtype (· ∈ V)
theorem graph_numbers (E : Edges) (V : Vertices) : Numbers E (graphOn E V) (subNumber V) :=
  fun _ _ => Iff.rfl

@[simp] theorem univ_subNumber (V : Vertices) : univ.map (subNumber V) = V := by
  ext v
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := mem_map.mp h
    exact a.property
  · exact fun h => mem_map.mpr ⟨⟨v,h⟩,mem_univ _,rfl⟩

end Lax715214Proofs
