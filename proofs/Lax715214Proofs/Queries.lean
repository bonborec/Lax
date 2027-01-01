import Lax715214Proofs.Connected

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {I : Type} {C : Context I} {E : I → Edges}
    {V X Y : I → Vertices} {P Q : I → Family} {x y : I → ℕ}

theorem Can.adj (e : Can C E) (h : Can C x) (k : Can C y) :
    Can C (fun i => Adj (E i) (x i) (y i)) := by unfold Adj; fpt

theorem Can.ink (e : Can C E) (h : Can C x) (k : Can C y) :
    Can C (fun i => ink (E i) (x i) (y i)) := by unfold Lax715214Proofs.ink; fpt [Can.adj]

theorem Can.color (e : Can C E) (h : Can C X) (k : Can C Y) :
    Can C (fun i => color (E i) (X i) (Y i)) := by unfold Lax715214Proofs.color; fpt [Can.ink]

theorem Can.both (h : Can C X) : Can C (fun i => Both (X i)) := by unfold Both; fpt

theorem Can.red (e : Can C E) (h : Can C X) (k : Can C Y) :
    Can C (fun i => Red (E i) (X i) (Y i)) := (e.color h k).both

theorem Can.singles (v : Can C V) : Can C (fun i => singles (V i)) := by unfold Lax715214Proofs.singles; fpt

theorem Can.components (e : Can C E) (v : Can C V) (h : Can C x) :
    Can C (fun i => component (E i) (V i) (x i)) := by
  unfold component
  apply Can.closure v
  intro J D π u a lift _ hu ha
  have he := lift e
  have hx := lift h
  apply Can.or <;>
  fpt [Can.adj]

theorem Can.comps (e : Can C E) (v : Can C V) : Can C (fun i => comps (E i) (V i)) := by
  unfold Lax715214Proofs.comps; fpt [Can.components]

theorem Can.nbhd (e : Can C E) (v : Can C V) (h : Can C X) :
    Can C (fun i => nbhd (E i) (V i) (X i)) := by unfold Lax715214Proofs.nbhd;fpt [Can.adj]

theorem Can.restrict (p : Can C P) (h : Can C X) :
    Can C (fun i => restrict (P i) (X i)) := by unfold Lax715214Proofs.restrict; fpt

end
end Lax715214Proofs
