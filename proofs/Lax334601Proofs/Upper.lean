import Lax334601Proofs.Soundness
import Lax334601Proofs.Initial
import Lax334601Proofs.EndStep

namespace Lax334601Proofs.Upper
open Lax334601Proofs.Indexing Body Role Vertex Reduction Atom Build Chain
open Scene hiding base
open Shade
variable {A : Instance} {o : Order A} {a b : Piece A} {i j k r c : ℕ} {x y : Name}
attribute [local irreducible] Reduction.output

theorem constructBody (o : Order A) (h : Can (world A) (beforeCopy A c) (basic A)) :
    Can (world A) (withBody A c) (basic A) := by
  have build (i : ℕ) (hi : i ≤ slots A) : Made A (doneX o c i) (AtX o c i) := by
    induction i with
    | zero => exact initial o h
    | succ i ih => exact closing hi (center hi (ih (Nat.le_of_succ_le hi)))
  obtain ⟨l,hl,ml⟩ := build (slots A) le_rfl
  refine hl.congr lastBody ?_
  intro x y hx hy eq
  rw [← lastBase (ml _ hx),← lastBase (ml _ hy),eq]

theorem single {s : Name → Prop} (h : Can (world A) s (basic A)) (v : Name)
    (out : ¬s v) (T : List Role)
    (adj : ∀ x, s x → ((world A).edge v x ↔ role A x ∈ T)) :
    Can (world A) (fun x => s x ∨ x = v) (basic A) := by
  let R : Shade → Shade → Prop := fun z z' => z = reader ∧ ∃ g ∈ T, z' = base g
  let release : Shade → Shade := fun z => if z = reader then basic A v else z
  have small : Can (world A) (fun x => x = v) (fun _ => reader) := Can.singleton v
  refine h.attach (b := fun _ => reader) small (by rintro _ hx rfl; contradiction)
    (fun _ _ _ _ _ => rfl) code code_inj R ?_ ?_ ?_ ?_ release (fun _ => Iff.rfl) ?_ ?_
  · rintro _ x rfl hx
    rw [adj x hx]
    constructor
    · exact fun g => ⟨rfl,_,g,rfl⟩
    · rintro ⟨_,g,hg,eq⟩
      change base (role A x) = base g at eq
      cases eq
      exact hg
  · simp [R,basic]
  · simp [R]
  · simp [R,basic]
  · simp [release,basic]
  · rintro _ rfl; simp [release]

def checked (A : Instance) (c : ℕ) (l : List (List Role)) (x : Name) :=
  withBody A c x ∨ ∃ t ∈ l, x = (c,probe t)

theorem probe_before {t} (hx : withBody A c x) :
    (world A).edge (c,probe t) x ↔ role A x ∈ t := by
  change adjacent A _ _ ↔ _
  rcases hx with (⟨lt,_⟩|⟨g,rfl⟩)|⟨v,_,rfl⟩
  · simp [adjacent,across,ne_of_gt lt,lt,not_lt_of_ge lt.le,role,signature]
  · simp [adjacent,across,within,layer,signature,role]
  · simp [adjacent,bv,across,within,layer,signature,role]

theorem probes (h : Can (world A) (withBody A c) (basic A)) (l : List (List Role))
    (sub : ∀ t ∈ l, t ∈ tests) (nd : l.Nodup) :
    Can (world A) (checked A c l) (basic A) := by
  induction l with
  | nil => exact h.congr (by simp [checked]) (fun _ _ _ _ e => e)
  | cons t l ih =>
    obtain ⟨nt,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨ht,sub⟩ := List.forall_mem_cons.mp sub
    have nb := (by decide : ∀ t ∈ tests, b1 ∉ t) t ht
    have out : ¬checked A c l (c,probe t) := by
      simp [checked,withBody,seed,beforeCopy,bv,nt]
    have adj (x : Name) (hx : checked A c l x) :
        (world A).edge (c,probe t) x ↔ role A x ∈ t := by
      rcases hx with hx|⟨u,_,rfl⟩
      · exact probe_before hx
      · change adjacent A _ _ ↔ _
        simp [adjacent,across,within,role,signature,nb,layer]
    refine (single (ih sub nd) _ out t adj).congr ?_ (fun _ _ _ _ e => e)
    intro x
    simp [checked]
    grind

theorem universal_before (hx : checked A c tests x) :
    (world A).edge (c,universal) x ↔ role A x ∈ roles := by
  have before : x.1 < c ∨ x.1 = c ∧ layer x.2 < layer universal := by
    rcases hx with ((⟨lt,_⟩|⟨g,rfl⟩)|⟨v,_,rfl⟩)|⟨t,_,rfl⟩
    · exact .inl lt
    all_goals exact .inr ⟨rfl,by simp [layer,bv]⟩
  exact iff_of_true (.inr (.inl ⟨before,role_in _⟩)) (role_in _)

theorem block_iff {a : Atom} : a ∈ block A ↔
    (∃ g, a = dummy g) ∨ (∃ v ∈ vertices A, a = body v) ∨
    (∃ t ∈ tests, a = probe t) ∨ a = universal := by
  cases a <;> simp [block,role_in]

theorem nextCopy (x : Name) :
    checked A c tests x ∨ x = (c,universal) ↔ beforeCopy A (c+1) x := by
  obtain ⟨i,a⟩ := x
  simp only [checked,withBody,seed,beforeCopy,bv,Prod.mk.injEq,block_iff]
  grind

theorem copy (o : Order A) (h : Can (world A) (beforeCopy A c) (basic A)) :
    Can (world A) (beforeCopy A (c+1)) (basic A) := by
  have out : ¬checked A c tests (c,universal) := by
    simp [checked,withBody,seed,beforeCopy,bv]
  exact (single (probes (constructBody o h) tests (fun _ ht => ht) (by decide)) _
    out roles (fun _ => universal_before)).congr nextCopy (fun _ _ _ _ e => e)


theorem allCopies (o : Order A) (c : ℕ) : Can (world A) (beforeCopy A c) (basic A) := by
  induction c with
  | zero => exact Can.empty (by simp [beforeCopy])
  | succ c ih => exact copy o ih

theorem mem_output (A : Instance) (x : Name) :
    x ∈ output A ↔ beforeCopy A 137 x := by
  unfold output
  obtain ⟨i,a⟩ := x
  simp [beforeCopy,List.mem_flatMap,List.mem_map]

open Lax271696.CliqueExpr

theorem completeness (hs : Solves A) : ∃ e : Tree A, ValidFor e (Reduction.graph A) := by
  obtain ⟨o⟩ := Order.of_solution hs
  have full (i : Fin (world A).n) : beforeCopy A 137 ((world A).name i) :=
    (mem_output A _).mp (List.get_mem _ _)
  have nonempty : ∃ i, beforeCopy A 137 ((world A).name i) :=
    ⟨ix A 0 universal,full _⟩
  obtain ⟨e,he⟩ := allCopies o 137 (fun _ => 0) (fun _ _ _ _ _ => rfl) nonempty
  refine ⟨e,he.valid,?_,?_⟩
  · ext i
    exact iff_of_true ((he.mem i).mpr (full i)) (Finset.mem_univ _)
  · ext i j
    exact ⟨he.sub i j,he.complete i j (full i) (full j)⟩

theorem specification (A : Instance) :
    (∃ e : Tree A, ValidFor e (Reduction.graph A)) ↔ Solves A :=
  ⟨fun ⟨_,hv⟩ => soundness hv,completeness⟩

end Lax334601Proofs.Upper
