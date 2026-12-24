import Lax334601Proofs.Ram.Bounded

namespace Lax334601Proofs.Machine
variable {α β γ V U : Type} {X : Context α} {Y : Context β} {Z : Context γ}
  {l m : α → List V} {π : β → α}

def tally (l : List V) (f : V → ℕ → ℕ) :=
  (l.zipIdx.map fun p => f p.1 p.2).sum

def stream (l : List V) (f : V → ℕ → List ℕ) :=
  l.zipIdx.flatMap fun p => f p.1 p.2

def start (l : List V) (f : V → List U) (i : ℕ) :=
  ((l.take i).flatMap f).length

theorem tally_cons (x : V) (l : List V) (f : V → ℕ → ℕ) :
    tally (x::l) f = f x 0 + tally l (fun v i => f v (i+1)) := by
  unfold tally
  rw [List.zipIdx_cons',List.map_cons,List.sum_cons,List.map_map]
  rfl

theorem stream_cons (x : V) (l : List V) (f : V → ℕ → List ℕ) :
    stream (x::l) f = f x 0 ++ stream l (fun v i => f v (i+1)) := by
  unfold stream
  rw [List.zipIdx_cons',List.flatMap_cons,List.flatMap_map]
  rfl

theorem tally_append (l m : List V) (f : V → ℕ → ℕ) :
    tally (l ++ m) f = tally l f + tally m (fun v i => f v (l.length + i)) := by
  unfold tally
  rw [List.zipIdx_append,List.map_append,List.sum_append,Nat.zero_add,
    List.zipIdx_eq_map_add (l := m) (i := l.length),List.map_map]
  rfl

theorem stream_append (l m : List V) (f : V → ℕ → List ℕ) :
    stream (l ++ m) f = stream l f ++ stream m (fun v i => f v (l.length+i)) := by
  unfold stream
  rw [List.zipIdx_append,List.flatMap_append,Nat.zero_add,
    List.zipIdx_eq_map_add (l := m) (i := l.length),List.flatMap_map]

theorem zip_range (n : ℕ) : (List.range n).zipIdx = (List.range n).map (fun i => (i,i)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.zipIdx_append,List.map_append,ih]; simp

theorem tally_range (n) (f : ℕ → ℕ → ℕ) :
    tally (List.range n) f = total (fun i => f i i) n := by
  rw [tally,zip_range,List.map_map]; rfl

theorem stream_range (n) (f : ℕ → ℕ → List ℕ) :
    stream (List.range n) f = prints (fun i => f i i) n := by
  rw [stream,zip_range,List.flatMap_map]; rfl

theorem tally_length (l : List V) : tally l (fun _ _ => 1) = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [tally_cons,ih,Nat.add_comm]

theorem tally_const_zero (l : List V) : tally l (fun _ _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [tally_cons,ih]

theorem stream_const_nil (l : List V) : stream l (fun _ _ => []) = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [stream_cons,ih]

theorem start_tally (l : List V) (f : V → List U) (i) :
    start l f i = tally l (fun v j => if j < i then (f v).length else 0) := by
  induction l generalizing i with
  | nil => simp [start,tally]
  | cons x l ih =>
    cases i with
    | zero => simp [start,tally_const_zero]
    | succ i =>
      have he : start (x::l) f (i+1) = (f x).length + start l f i := by
        simp [start]
      rw [he,ih,tally_cons]
      simp

theorem tally_flat (l : List V) (f : V → List U) (g : U → ℕ → ℕ) :
    tally (l.flatMap f) g =
      tally l (fun v i => tally (f v) (fun u j => g u (start l f i + j))) := by
  induction l generalizing g with
  | nil => simp [tally]
  | cons x l ih =>
    rw [List.flatMap_cons,tally_append,ih,tally_cons]
    simp [start,Nat.add_assoc]

theorem stream_flat (l : List V) (f : V → List U) (g : U → ℕ → List ℕ) :
    stream (l.flatMap f) g =
      stream l (fun v i => stream (f v) (fun u j => g u (start l f i + j))) := by
  induction l generalizing g with
  | nil => simp [stream]
  | cons x l ih =>
    rw [List.flatMap_cons,stream_append,ih,stream_cons]
    simp [start,Nat.add_assoc]

theorem tally_map (l : List V) (f : V → U) (g : U → ℕ → ℕ) :
    tally (l.map f) g = tally l (fun v i => g (f v) i) := by
  rw [tally,List.zipIdx_map,List.map_map]; rfl

theorem stream_map (l : List V) (f : V → U) (g : U → ℕ → List ℕ) :
    stream (l.map f) g = stream l (fun v i => g (f v) i) := by
  rw [stream,List.zipIdx_map,List.flatMap_map]; rfl

end Lax334601Proofs.Machine
