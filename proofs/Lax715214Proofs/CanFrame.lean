import Lax715214Proofs.Endpoints

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {I : Type} {C : Context I} {e l : I → Edges}
    {v x y z a b k d : I → Vertices} {p q : I → Family} {f g h : I → Frame}
    {u w n : I → ℕ}

theorem Can.getHood (ce : Can C e) (cz : Can C z) (cu : Can C u) :
    Can C (fun i => hood (e i) (z i) (u i)) := by unfold hood; fpt [Can.adj]

theorem Can.getExpand (ce : Can C e) (cx : Can C x) (cz : Can C z) (cp : Can C p) :
    Can C (fun i => expand (e i) (x i) (z i) (p i)) := by
  unfold expand;fpt [Can.getHood]

theorem Can.getMask (ce : Can C e) (cx : Can C x) (cz : Can C z) (ck : Can C k) :
    Can C (fun i => mask (e i) (x i) (z i) (k i)) := by
  unfold mask; fpt [Can.getHood,Can.getExpand]

theorem Can.getLabels (cl : Can C l) (ck : Can C k) :
    Can C (fun i => labels (l i) (k i)) := by unfold labels;fpt

theorem Can.getNear (cp : Can C p) (cx : Can C x) :
    Can C (fun i => near (p i) (x i)) := by unfold near;fpt

theorem Can.getFar (cp : Can C p) (cx : Can C x) :
    Can C (fun i => far (p i) (x i)) := by unfold far;fpt

theorem Can.getPiece (cp : Can C p) (cx : Can C x) :
    Can C (fun i => piece (p i) (x i)) := (cp.getNear cx).flat

theorem Can.getCell {ι : Type} [Pack ι] [Ranked ι] [DecidableEq ι] {t : I → Table ι} {r : I → ι}
    (ct : Can C t) (cr : Can C r) : Can C (fun i => cell (t i) (r i)) := by
  unfold cell;fpt

theorem Can.getKeys (cf : Can C f) : Can C (fun i => (f i).keys) := (Frame.read cf).fst.fst

theorem Can.getAddr (cf : Can C f) : Can C (fun i => (f i).addr) :=
  (Can.empty _).insert cf.getKeys

theorem Can.getIn (cf : Can C f) (ck : Can C k) : Can C (fun i => (f i).inside (k i)) :=
  (Frame.read cf).fst.snd.fst.getCell ck

theorem Can.getOut (cf : Can C f) (ck : Can C k) : Can C (fun i => (f i).outside (k i)) :=
  (Frame.read cf).fst.snd.snd.fst.getCell ck

theorem Can.getTags (cf : Can C f) (ck : Can C k) : Can C (fun i => (f i).tags (k i)) :=
  (Frame.read cf).fst.snd.snd.snd.getCell ck

theorem Can.getMatrix (cf : Can C f) (ck : Can C k) (cd : Can C d) :
    Can C (fun i => (f i).matrix (k i) (d i)) :=
  (Frame.read cf).snd.fst.getCell (ck.pair cd)

theorem Can.getRoom (cf : Can C f) (ck : Can C k) : Can C (fun i => (f i).room (k i)) :=
  ((Frame.read cf).snd.snd.fst.getCell ck).card

theorem Can.getDust (cf : Can C f) : Can C (fun i => (f i).dust) :=
  (Frame.read cf).snd.snd.snd.fst

theorem Can.getAway (cf : Can C f) : Can C (fun i => (f i).away) :=
  (Frame.read cf).snd.snd.snd.snd

theorem Can.isParts (cv : Can C v) (cp : Can C p) :
    Can C (fun i => Parts (v i) (p i)) := by
  let test := fun i =>
    (∀ T ∈ p i, T.Nonempty ∧ T ⊆ v i) ∧ (∀ r ∈ v i, ∃ T ∈ p i, r ∈ T) ∧
    ∀ T ∈ p i, ∀ U ∈ p i, (T ∩ U).Nonempty → T = U
  have t : Can C test := by unfold test;fpt
  apply t.iff
  intro i
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨fun h => (a _ h).1,fun h => (a _ h).2,fun {x} => b x,fun {A B} t u {_} hx hy =>
      c _ t _ u ⟨_,mem_inter.mpr ⟨hx,hy⟩⟩⟩
  intro m
  exact ⟨fun _ h => ⟨m.ne h,m.sub h⟩,fun _ h => m.cover h,fun _ t _ u => m.eq_of_inter t u⟩

theorem Can.isMarked (cp : Can C p) (cx : Can C x) (ca : Can C a) :
    Can C (fun i => Marked (p i) (x i) (a i)) := by
  have h : Can C (fun i => a i ⊆ x i ∧ ∀ T ∈ hidden (p i) (x i) (a i), T ⊆ x i) := by
    unfold hidden;fpt [Can.getFar,Can.getNear]
  exact h.iff fun _ => ⟨fun ⟨u,v⟩ => ⟨u,fun {T} t => v T t⟩,
    fun m => ⟨m.sub,fun _ t => m.pure t⟩⟩

theorem Can.isRefines (cp : Can C p) (cq : Can C q) :
    Can C (fun i => Refines (p i) (q i)) := by
  unfold Refines; fpt

theorem Can.compatible (ca : Can C a) (cb : Can C b) (cp : Can C p) (cq : Can C q)
    (cu : Can C u) (cw : Can C w) (cn : Can C n) :
    Can C (fun i => Compatible (a i) (b i) (p i) (q i) (u i) (w i) (n i)) := by
  unfold Compatible; fpt [Can.isRefines,Can.restrict]

end
end Lax715214Proofs
