import Lax715214Proofs.BandPadProgram

namespace Lax715214Proofs.Band.Poly

open Lax528502Proofs WordPrograms WordEnumeration WordLogic SatMarks
open scoped Classical

variable {X : Type} {src : X → Tape} {ts : X → List Tag} {c d : Cells ts}

theorem forward_test (hc : Address src c) (hd : Address src d)
    (k l : Fin 4) (p q : Point) :
    Predicate src (fun x => forward (layer (c x) k,p) (layer (d x) l,q)) :=
  WordLogic.and (WordLogic.eq (add (layer_val hc k) (literal _ 1)) (layer_val hd l))
    (const_pred _ (arc p q))

theorem edge_test (input : Input src ts) (hc : Address src c) (hd : Address src d)
    (b e : Bool) (k l : Kind) :
    Predicate src (fun x => Edge (board (ts x)).spec (atRail (c x,b) k) (atRail (d x,e) l)) := by
  rcases k with ⟨k,p⟩ | ⟨f,v⟩ | ⟨j,i,u⟩ <;> rcases l with ⟨l,q⟩ | ⟨a,w⟩ | ⟨m,o,t⟩
  · exact WordLogic.and (WordLogic.or (forward_test hc hd k l p q) (forward_test hd hc l k q p))
      (const_pred src (b = e))
  · exact test_edge input hc hd k p b e a w
  · simp only [atRail,Edge,attached_sig]
    have g := group_val input hd e m
    exact WordLogic.or (single_test input g hc o t k p b) (shared_test input g hc o t k p)
  · exact test_edge input hd hc l q e b f v
  · exact const_pred src False
  · simp only [atRail,Edge,attached_tri]
    have g := group_val input hd e m
    exact WordLogic.or (choice_test input g hc o t b f none) (choice_test input g hc o t b f v)
  · simp only [atRail,Edge,attached_sig]
    have g := group_val input hc b j
    exact WordLogic.or (single_test input g hd i u l q e) (shared_test input g hd i u l q)
  · simp only [atRail,Edge,attached_tri]
    have g := group_val input hc b j
    exact WordLogic.or (choice_test input g hd i u e a none) (choice_test input g hd i u e a w)
  · exact guard_test input (group_val input hc b j) (group_val input hd e m) i o u t

theorem place_val (input : Input src ts) (hc : Address src c) (b : Bool) :
    Scalar src (fun x => place (board (ts x)).cols (c x,b)) := by
  have pos := add hc (literal _ 1)
  have last := sub (total input).scalar (cols input).scalar
  exact scalar_cases (const_pred src (b = true))
    (add pos (WordPrograms.min (cols input).scalar (sub pos (literal _ 1))))
    (add pos (sub pos last))

theorem key_val (input : Input src ts) (hc : Address src c) (b : Bool) :
    Scalar src (fun x => railKey (board (ts x)).cols (c x,b)) :=
  add (mul (literal _ 2) (place_val input hc b)) (literal _ b.toNat)

theorem rank_sum {N : ℕ} (n : ℕ) (r : Rail N) : rank n r =
    ∑ i : Cell N, ((if railKey n (i,true) < railKey n r then 1 else 0) +
      (if railKey n (i,false) < railKey n r then 1 else 0)) := by
  simp only [rank,earlier,Finset.card_filter,Fintype.sum_prod_type,Fintype.sum_bool]

theorem rank_val (input : Input src ts) (hc : Address src c) (b : Bool) :
    Scalar src (fun x => rank (board (ts x)).cols (c x,b)) := by
  let n (x : X) := (board (ts x)).total
  let v (x : X) (i : Fin (n x)) (e : Bool) :=
    if railKey (board (ts x)).cols (i,e) < railKey (board (ts x)).cols (c x,b) then 1 else 0
  simp only [rank_sum]
  refine sum_fin n (fun x i => v x i true + v x i false) (total input) ?_
  have hi : Input (indexed src n) (fun t => ts t.1) := WordEnumeration.lift n input
  have here : Address (indexed src n) (ts := fun t => ts t.1) (fun t => t.2) := index n
  have bound : Scalar (indexed src n) (fun t => railKey (board (ts t.1)).cols (c t.1,b)) :=
    WordEnumeration.lift n (key_val input hc b)
  have item (e : Bool) : Scalar (indexed src n) (fun t => v t.1 t.2 e) :=
    scalar_cases (WordPrograms.compare (key_val hi here e) bound) (literal _ 1) (literal _ 0)
  exact add (item true) (item false)

theorem number_val (input : Input src ts) (hc : Address src c) (b : Bool) (k : Kind) :
    Scalar src (fun x => (number (board (ts x)).cols (atRail (c x,b) k)).val) := by
  simp only [number_at]
  exact add (literal _ (offset k).val) (mul (literal _ blockSize) (rank_val input hc b))

end Lax715214Proofs.Band.Poly
