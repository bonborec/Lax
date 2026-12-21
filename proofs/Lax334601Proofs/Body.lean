import Lax334601.ThreePartition

/-!
The clock order is $X_0,Y_1,X_1,\ldots,Y_n,X_n$ with $n=14mb$.
Clock groups have seven common guard roles. The final group has an
additional guard. Each item contributes a path of $14a_j$ cliques of
order six, with one edge between consecutive cliques.
-/
namespace Lax334601Proofs.Body

set_option genSizeOfSpec false

open Lax334601.ThreePartition

def slots (A : Instance) := 14 * (A.m * A.b)

inductive Role
  | b1 | b2 | b3 | b4 | f1 | f2 | f3 | c1 | c2 | h | d
  deriving DecidableEq
open Role

def guards := [b1,b2,b3,b4,f1,f2,f3]
def roles := guards ++ [c1,c2,h,d]

/-- False denotes the first coordinate, true the second. -/
def C (t : Bool) := if t then c2 else c1
def S (i : Nat) : List Role := if i % 2 = 0 then [d] else []

inductive Clock
  | guard (r : Role) | u | w (t : Bool) | x (t : Bool) | y (t : Bool)
  | e | q1 | q2 | q3 | q4 | h1 | h2
  deriving DecidableEq

/-- Clock index 2i names Xᵢ and 2i−1 names Yᵢ. -/
def clockGroup (A : Instance) (r : Nat) : List Clock :=
  let i := r / 2
  guards.map Clock.guard ++
    (if r % 2 = 1 then [.u] else
      (if i = 0 then [.q1,.q2,.q3,.q4] else [.x false,.x true,.y false,.y true]) ++
      (if i = slots A then [.guard h,.h1,.h2,.e] else
        [.w false,.w true] ++ (if i ≠ 0 ∧ 14*A.b ∣ i then [.e] else [])))

def clockSig (A : Instance) (r : Nat) : Clock → Role × List Role
  | .guard g => (g,[])
  | .u => (h,[f1,c1,c2])
  | .w t => (C t,[h,if t then f3 else f2] ++ S (r/2+1))
  | .x t => (C t,if r = 2*slots A then [d] else [h])
  | .y t => (C t,[])
  | .e => if r = 2*slots A then (d,[f1]) else (c1,[d])
  | .q1 => (f1,[c1])
  | .q2 => (f1,[c2])
  | .q3 => (f1,[c1,c2])
  | .q4 => (f1,[d])
  | .h1 => (h,[c1,b2])
  | .h2 => (h,[c2,b3,b4])

/-- An item group has one vertex per listed role. -/
def itemRoles := [b1,b2,b3,b4,c1,c2]
def demand (g : Role) : Prop := g = c1 ∨ g = c2

def itemRead (k : Nat) (g : Role) : List Role :=
  if g = c1 ∨ g = c2 then h :: S k
  else if g = b1 ∨ g = (if k % 2 = 1 then b2 else b3) then [d] else []

inductive Vertex
  | clock (r : Nat) (v : Clock)
  | item (j k : Nat) (g : Role)
  deriving DecidableEq

def vertices (A : Instance) : List Vertex :=
  ((List.range (2*slots A+1)).flatMap fun r =>
    (clockGroup A r).map (Vertex.clock r)) ++
  ((List.range (3*A.m)).flatMap fun j =>
    (List.range (14*A.a j)).flatMap fun k =>
      itemRoles.map (Vertex.item j (k+1)))

def sig (A : Instance) : Vertex → Role × List Role
  | .clock r v => clockSig A r v
  | .item _ k g => (g,itemRead k g)

def earlier (A : Instance) (r : Nat) (v : Clock) (s : Nat) (w : Clock) : Prop :=
  match v,w with
  | .w _,.u | .u,.x _ => s ≠ r+1 ∧ (clockSig A r v).1 ∈ (clockSig A s w).2
  | .u,.y _ => s = r+1
  | _,_ => (clockSig A r v).1 ∈ (clockSig A s w).2

def mixed (A : Instance) (r : Nat) (v : Clock) (g : Role) : Prop :=
  (v = .u ∧ demand g) ∨ (r = 2*slots A ∧ g ∈ (clockSig A r v).2)

def edge (A : Instance) : Vertex → Vertex → Prop
  | .clock r v,.clock s w =>
    if r = s then v ≠ w else if r < s then earlier A r v s w else earlier A s w r v
  | .item j k g,.item i l t =>
    j = i ∧ ((k = l ∧ g ≠ t) ∨ (g = b1 ∧ t = b1 ∧ (k+1 = l ∨ l+1 = k)))
  | .clock r v,.item _ _ g | .item _ _ g,.clock r v => mixed A r v g

end Lax334601Proofs.Body
