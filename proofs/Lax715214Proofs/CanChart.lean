import Lax715214Proofs.Gather
import Lax715214Proofs.CanRules

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {I : Type} {C : Context I} {e l : I → Edges}
    {v x y u a b : I → Vertices} {p q : I → Family} {f g h : I → Frame}
    {w n r : I → ℕ} {S : I → Finset Trace} {Z : I → Finset Entry}

theorem Can.readTest {s t : I → Trace} (cs : Can C s) (ct : Can C t) (cn : Can C n) :
    Can C (fun i => ReadStep (s i) (t i) (n i)) := by unfold ReadStep push; fpt

theorem Can.writeTest {s t : I → Trace} (cs : Can C s) (ct : Can C t) (cn : Can C n) :
    Can C (fun i => WriteStep (s i) (t i) (n i)) := by unfold WriteStep push; fpt

theorem Can.nextHideTest {s t : I → Pairing} (cs : Can C s) (ct : Can C t) :
    Can C (fun i => nextHide (s i) (t i)) := by
  unfold nextHide; fpt [Can.readTest,Can.writeTest]

theorem Can.hiddenPairsCalc (ce : Can C e) (cb : Can C b) (cs : Can C S) :
    Can C (fun i => hiddenPairs (e i) (b i) (S i)) := by
  unfold hiddenPairs accessible
  apply Can.closure (cs.product cs)
  intro J D π z t lift small cz ct
  have E := lift ce
  have B := lift cb
  unfold initialHide
  fpt [Can.hideTest,Can.nextHideTest]

theorem Can.nextAddTest {s t : I → Triple} (ca : Can C a) (cb : Can C b) (cs : Can C s)
    (ct : Can C t) : Can C (fun i => nextAdd (a i) (b i) (s i) (t i)) := by
  unfold nextAdd
  fpt [Can.readTest,Can.writeTest,Can.compatible,Can.getKeys]

theorem Can.initAddTest {t : I → Triple} (cp : Can C p) (cx : Can C x) (cy : Can C y)
    (ca : Can C a) (cb : Can C b) (ct : Can C t) :
    Can C (fun i => initialAdd (p i) (x i) (y i) (a i) (b i) (t i)) := by
  unfold initialAdd
  fpt [Can.getKeys,Can.isMarked,Can.restrict]

theorem Can.triplesCalc (ce : Can C e) (cv : Can C v) (cx : Can C x) (cy : Can C y)
    (ca : Can C a) (cb : Can C b) (cp : Can C p) (cs : Can C S) :
    Can C (fun i => triples (e i) (v i) (x i) (y i) (a i) (b i) (p i) (S i)) := by
  unfold triples accessible
  apply Can.closure (cs.product (cs.product cs))
  intro J D π z t lift small cz ct
  have E := lift ce
  have V := lift cv
  have X := lift cx
  have Y := lift cy
  have A := lift ca
  have B := lift cb
  have P := lift cp
  fpt [Can.addTest,Can.initAddTest,Can.nextAddTest]

theorem Can.getFrames {t : I → Trace} (ct : Can C t) :
    Can C (fun i => frames (t i)) := by unfold frames; fpt

theorem Can.inferenceTest {t : I → Entry} (ce : Can C e) (cl : Can C l) (cv : Can C v)
    (cp : Can C p) (cs : Can C S) (cz : Can C Z) (ct : Can C t) :
    Can C (fun i => inference (e i) (l i) (v i) (p i) (S i) (Z i) (t i)) := by
  unfold inference
  fpt [Can.getFrames,Can.baseTest,Can.hiddenPairsCalc,Can.triplesCalc]

theorem Can.projectCalc (cz : Can C Z) :
    Can C (fun i => projectWords (Z i)) := by unfold projectWords; fpt

theorem Can.chartCalc (ce : Can C e) (cl : Can C l) (cv : Can C v) (cp : Can C p)
    (cz : Can C Z) : Can C (fun i => chart (e i) (l i) (v i) (p i) (Z i)) := by
  apply cz.closure
  intro J D π z t lift small cR ct
  exact (lift ce).inferenceTest (lift cl) (lift cv) (lift cp) (lift cz.projectCalc) cR ct

theorem Can.outputCalc (ce : Can C e) (cl : Can C l) (cv : Can C v) (cp : Can C p)
    (cz : Can C Z) : Can C (fun i => output (e i) (l i) (v i) (p i) (Z i)) := by
  unfold output
  fpt [Can.chartCalc,Can.getFrames,Can.rootTest,Can.doneTest]

end
end Lax715214Proofs
