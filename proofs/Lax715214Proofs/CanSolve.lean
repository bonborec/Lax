import Lax715214Proofs.CanChart

/-! Running time for full enumeration. Trace length, alphabet size
and the number of components away from the separator are all bounded
in the parameter. The anchor choices cost a polynomial of fixed degree. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {I : Type} {C : Context I} {e l : I → Edges}
    {v x y u a b : I → Vertices} {p q : I → Family} {f g h : I → Frame}
    {w n r : I → ℕ} {S : I → Finset Trace} {Z : I → Finset Entry}

theorem Can.traceCalc {F : I → Finset Frame} (cF : Can C F) (cn : Can C n)
    (kF : Small C (fun i => (F i).card)) (kn : Small C n) :
    Can C (fun i => traces (F i) (n i)) :=
  cF.product (Can.words (((Can.lit C 2).range).product cF) cn
    ((Small.lit C (Finset.range 2).card).product kF) kn)

theorem Can.entriesAt (ce : Can C e) (cl : Can C l) (cv : Can C v) (cx : Can C x)
    (ca : Can C a) (cn : Can C n) (kn : Small C n)
    (kr : Small C r) (sh : ∀ i, Covered (e i) (v i) (r i) (x i))
    (ka : Small C (fun i => (a i).card)) (kt : Small C (fun i => (labels (l i) (v i)).card)) :
    Can C (fun i => (traces (alphabet (e i) (l i) (v i) (x i) (a i)) (n i)).image
      (fun t => (x i,a i,t))) := by
  have t := (ce.getAlphabet cl cv cx ca sh kr ka kt).traceCalc cn
    (Small.alphabetCard sh kr ka kt) kn
  apply t.image
  fpt

theorem Can.spaceCalc (ce : Can C e) (cl : Can C l) (cv : Can C v) (cf : Can C q)
    (cn : Can C n) (kn : Small C n) (kr : Small C r)
    (sh : ∀ i, ∀ X ∈ q i, Covered (e i) (v i) (r i) X)
    (kt : Small C (fun i => (labels (l i) (v i)).card)) :
    Can C (fun i => space (e i) (l i) (v i) (q i) (n i)) := by
  unfold space
  apply cf.biUnion
  apply (cf.member.choices 2220).biUnion
  refine Can.entriesAt ((ce.lift _).lift _) ((cl.lift _).lift _) ((cv.lift _).lift _)
    (cf.member.lift _) (cf.member.choices 2220).member ((cn.lift _).lift _)
    ((kn.lift _).lift _) ((kr.lift _).lift _) (fun j => sh _ _ j.1.2.property)
    ((Small.lit _ 2220).of_le fun j => (mem_choices.mp j.2.property).2) ((kt.lift _).lift _)

theorem Can.periodCalc (cr : Can C r) (cn : Can C n) (kr : Small C r) (kn : Small C n) :
    Can C (fun i => period (r i) (n i)) := by
  unfold period
  generalize 2220+432 = d
  unfold quietLimit stableLimit maskLimit
  fpt

theorem Small.periodCalc (kr : Small C r) (kn : Small C n) :
    Small C (fun i => period (r i) (n i)) := by
  unfold period
  generalize 2220+432 = d
  unfold quietLimit stableLimit maskLimit
  fpt

theorem Can.solveCalc (ce : Can C e) (cl : Can C l) (cv : Can C v) (cu : Can C u)
    (cf : Can C q) (cp : Can C p) (kx : Small C (fun i => (v i \ u i).card))
    (kt : Small C (fun i => (labels (l i) (v i)).card))
    (kb : Small C (fun i => Lax715214Proofs.cap (q i))) (kn : Small C n)
    (few : ∀ i, Few (e i) (u i) (q i) (n i)) (uv : ∀ i, u i ⊆ v i) :
    Can C (fun i => solve (e i) (l i) (v i) (u i) (q i) (p i)) := by
  have cs := (ce.cuts cv cu cf (kx.shieldSize kb) kn few).sides
  have kr := (Small.lit C 5).mul (kx.shieldSize kb)
  have cr : Can C (fun i => 5 * shieldSize (v i) (u i) (q i)) := by
    unfold shieldSize; fpt [Can.cap]
  exact ce.outputCalc cl cv cp (ce.spaceCalc cl cv cs
    ((Can.lit C 10).mul (cr.periodCalc (cl.getLabels cv).card kr kt))
    ((Small.lit C 10).mul (kr.periodCalc kt)) kr (fun i _ h => sides_covered (uv i) h) kt)

end
end Lax715214Proofs
