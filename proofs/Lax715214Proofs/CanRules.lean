import Lax715214Proofs.CanFrame

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {I : Type} {C : Context I} {e l : I → Edges}
    {v x y z a b k d : I → Vertices} {p q : I → Family} {f g h : I → Frame}
    {u w n : I → ℕ}

theorem Can.jointMatrixTest (ce : Can C e) (ca : Can C a) (cb : Can C b) (cf : Can C f)
    (cg : Can C g) (ck : Can C k) (cd : Can C d) :
    Can C (fun i => jointMatrix (e i) (a i) (b i) (f i) (g i) (k i) (d i)) := by
  unfold jointMatrix; fpt [Can.getMatrix,Can.getIn,Can.color]

theorem Can.combineTest (ce : Can C e) (cv : Can C v) (cx : Can C x) (cy : Can C y)
    (ca : Can C a) (cb : Can C b) (cf : Can C f) (cg : Can C g) (ch : Can C h) :
    Can C (fun i => Combine (e i) (v i) (x i) (y i) (a i) (b i) (f i) (g i) (h i)) := by
  unfold Combine
  fpt [Can.getDust,Can.getMask,Can.getIn,Can.getAddr,Can.getTags,Can.getMatrix,Can.jointMatrixTest]

theorem Can.getAttach (ce : Can C e) (cv : Can C v) (cx : Can C x) (cb : Can C b)
    (cg : Can C g) (ch : Can C h) (ck : Can C k) :
    Can C (fun i => attachment (e i) (v i) (x i) (b i) (g i) (h i) (k i)) := by
  unfold attachment;fpt [Can.getMask,Can.getIn,Can.getOut]

theorem Can.getRem (ce : Can C e) (cv : Can C v) (cx : Can C x)
    (ca : Can C a) (cb : Can C b) (cg : Can C g) (ch : Can C h) :
    Can C (fun i => remainder (e i) (v i) (x i) (a i) (b i) (g i) (h i)) := by
  unfold remainder;fpt [Can.getMask,Can.getAway,Can.getDust,Can.getKeys,Can.getFar,Can.getIn,Can.getOut]

theorem Can.expectTest (ce : Can C e) (cv : Can C v) (cx : Can C x)
    (ca : Can C a) (cb : Can C b) (cf : Can C f) (cg : Can C g) (ch : Can C h) :
    Can C (fun i => Expectations (e i) (v i) (x i) (a i) (b i) (f i) (g i) (h i)) := by
  unfold Expectations
  fpt [Can.getOut,Can.getAway,Can.getRem,Can.getNear,Can.getKeys,Can.getAttach]

theorem Can.apartTest (ce : Can C e) (cv : Can C v) (cx : Can C x)
    (ca : Can C a) (cb : Can C b) (cf : Can C f) (cg : Can C g) (ch : Can C h) :
    Can C (fun i => Apart (e i) (v i) (x i) (a i) (b i) (f i) (g i) (h i)) := by
  unfold Apart
  fpt [Can.getFar,Can.getKeys,Can.getDust,Can.red,Can.getAttach]

theorem Can.addTest (ce : Can C e) (cv : Can C v) (cx : Can C x) (cy : Can C y)
    (ca : Can C a) (cb : Can C b) (cf : Can C f) (cg : Can C g) (ch : Can C h) :
    Can C (fun i => AddFrame (e i) (v i) (x i) (y i) (a i) (b i) (f i) (g i) (h i)) := by
  unfold AddFrame
  fpt [Can.isParts,Can.getKeys,Can.restrict,Can.combineTest,Can.expectTest,Can.apartTest,Can.getRoom]

theorem Can.forgetTest (cb : Can C b) (cf : Can C f) (cg : Can C g) :
    Can C (fun i => Forget (b i) (f i) (g i)) := by
  unfold Forget
  fpt [Can.getKeys,Can.restrict,Can.getDust,Can.getFar,Can.getIn,Can.getAddr,Can.getTags,
    Can.getMatrix,Can.getPiece]

theorem Can.releaseTest (ce : Can C e) (cb : Can C b) (cf : Can C f) (cg : Can C g) :
    Can C (fun i => Release (e i) (b i) (f i) (g i)) := by
  unfold Release
  fpt [Can.getAway,Can.getOut,Can.getKeys,Can.getPiece,Can.getFar,Can.red,Can.getIn]

theorem Can.firesTest (ce : Can C e) (cf : Can C f) (ck : Can C k) (cd : Can C d) :
    Can C (fun i => fires (e i) (f i) (k i) (d i)) := by
  unfold fires
  fpt [Can.both,Can.getMatrix,Can.color,Can.getOut,Can.getIn]

theorem Can.payTest (ce : Can C e) (cb : Can C b) (cf : Can C f) (cg : Can C g) :
    Can C (fun i => Pay (e i) (b i) (f i) (g i)) := by
  unfold Pay
  fpt [Can.getNear,Can.getFar,Can.getKeys,Can.getRoom,Can.firesTest]

theorem Can.hideTest (ce : Can C e) (cb : Can C b) (cf : Can C f) (cg : Can C g) :
    Can C (fun i => Hide (e i) (b i) (f i) (g i)) := by
  unfold Hide;fpt [Can.forgetTest,Can.releaseTest,Can.payTest]

theorem Can.insideTest (ce : Can C e) (cl : Can C l) (cv : Can C v)
    (cx : Can C x) (ca : Can C a) (cp : Can C p) (cf : Can C f) :
    Can C (fun i => Inside (e i) (l i) (v i) (x i) (a i) (p i) (f i)) := by
  have t : Can C (fun i => (f i).keys = Lax715214Proofs.restrict (p i) (a i) ∧
      (∀ K ∈ (f i).addr, (f i).inside K = mask (e i) (x i) (v i \ x i) (piece (p i) K)) ∧
      (∀ K ∈ (f i).addr, (f i).tags K = labels (l i) (piece (p i) K)) ∧
      (∀ K ∈ (f i).addr, ∀ D ∈ (f i).addr, (f i).matrix K D =
        Lax715214Proofs.color (e i) (piece (p i) K) (piece (p i) D)) ∧
      (f i).dust = mask (e i) (x i) (v i \ x i) (Lax715214Proofs.flat (far (p i) (a i)))) := by
    fpt [Can.getKeys,Can.restrict,Can.getAddr,Can.getIn,Can.getMask,Can.getPiece,
      Can.getTags,Can.getLabels,Can.getMatrix,Can.color,Can.getDust,Can.getFar,Can.flat]
  exact t.iff fun _ => ⟨fun ⟨r,s,a,b,c⟩ => ⟨r,s,a,b,c⟩,
    fun z => ⟨z.keys,z.core,z.paint,z.rect,z.dust⟩⟩

theorem Can.baseTest (ce : Can C e) (cl : Can C l) (cv : Can C v)
    (cx : Can C x) (cp : Can C p) (cf : Can C f) :
    Can C (fun i => Base (e i) (l i) (v i) (x i) (p i) (f i)) := by
  unfold Base;fpt [Can.insideTest,Can.restrict]

theorem Can.rootTest (cf : Can C f) : Can C (fun i => Root (f i)) := by
  unfold Root; fpt [Can.getAway,Can.getAddr,Can.getOut,Can.getKeys,Can.getRoom,Can.both,Can.getMatrix]

theorem Can.doneTest (cf : Can C f) : Can C (fun i => Done (f i)) := by
  unfold Done;fpt [Can.getDust,Can.getKeys]

end
end Lax715214Proofs
