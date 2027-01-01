import Lax715214Proofs.Emit

namespace Lax715214Proofs.Machine
open Lax808846.Ram

def Term.space : Term → ℕ
  | .seq s t | .branch s t => max s.space t.space
  | .both s t => max (s.space+1) (t.space+2)
  | .loop s => s.space
  | _ => 0

def Term.code : Term → ℕ → ℕ → Program
  | .skip, _, _ => []
  | .lit n, r, _ => [.set r n]
  | .read, r, _ => [.inputLoad r r]
  | .op o, r, _ => [.load (r+1) r, .add r r 1, .load r r, o.instr r (r+1) r]
  | .left, r, _ => [.load r r]
  | .right, r, _ => [.add r r 1,.load r r]
  | .seq s t, r, i =>
    let f := s.code r i
    f ++ t.code r (i+f.length)
  | .both s t, r, i =>
    let f := s.code (r+1) (i+1)
    let g := t.code (r+2) (i+1+f.length+1)
    .add (r+1) r 2 :: (f ++ .add (r+2) r 2 :: (g ++ finishPair r))
  | .branch s t, r, i =>
    let f := s.code r (i+4)
    let j := i+4+f.length+1
    let g := t.code r j
    .load (r+1) r :: .add r r 1 :: .load r r :: .jzero (r+1) j ::
      (f ++ .jump (j+g.length) :: g)
  | .loop s, r, i =>
    let f := s.code r (i+2)
    .load (r+1) r :: .jzero (r+1) (i+2+f.length+1) ::
      (f ++ [.jump i,.add r r 1,.load r r])

variable {s : Term} {a z : Tree} {d r i j b c w : ℕ} {x : List ℕ}
    {p : Program} {m : Mem}

theorem splitCell (g : Good w b m) (hr : 3 ≤ r) (rb : r+2 < b)
    {q : Program} (h : At p i (.load (r+1) r :: .add r r 1 :: .load r r :: q))
    (ha : Holds b m (.pair a z) (m r)) :
    ∃ n, Path w b r p x i m (i+3) n 3 ∧ Holds b n a (n (r+1)) ∧ Holds b n z (n r) := by
  have l := deref (x := x) g (show 3 ≤ r+1 by omega) (by omega) (by omega) h.head
  have e := l.grow.regs r (by omega) (by omega)
  obtain ⟨n,k,hz,hn⟩ := second (x := x) l.ok hr (by omega) h.tail (by rw [e]; exact ha.grow l.grow)
  have he : n (r+1) = m (m r) := by
    rw [hn,put_same]
  have f := (l.mono (show r ≤ r+1 by omega) le_rfl).trans k
  refine ⟨n,f,?_,hz⟩
  rw [he]
  exact ha.2.2.1.grow f.grow

theorem execute (h : Eval x s a z c) (hr : 3 ≤ r) (rb : r + s.space + 2 < b)
    (g : Good w b m) (fit : m 0 + c < 2 ^ w) (harg : Holds b m a (m r))
    (atp : At p i (s.code r i)) :
    ∃ n, Path w b r p x i m (i+(s.code r i).length) n c ∧ Holds b n z (n r) := by
  induction h generalizing m r i with
  | skip =>
    exact ⟨m,fixed g Moves.refl,harg⟩
  | @lit a v =>
    simp only [Term.space] at rb
    have := g.room
    exact ⟨_,(assigned (x := x) g hr (by omega) (by omega : v < 2^w)
      (set atp.head (by omega) (by omega))).mono le_rfl (by omega),put_same _ _ _⟩
  | @read idx v h =>
    simp only [Term.space] at rb
    have := g.room
    rw [Holds] at harg
    have k := readAt (x := x) atp.head (by omega) (g.fits r) (v := v) (by rw [harg,h]) (by omega)
    exact ⟨_,(assigned g hr (by omega) (by omega) k).mono le_rfl (by omega),put_same _ _ _⟩
  | @op op u v =>
    simp only [Term.space] at rb
    have := g.room
    obtain ⟨n,k,h1,h2⟩ := splitCell (x := x) g hr rb atp harg
    rw [Holds] at h1 h2
    have step := arith (w := w) (x := x) (m := n) op atp.tail.tail.tail.head
      (by omega) (by omega) (by omega) (v := op.fn u v) (by rw [h1,h2]) (by omega)
    exact ⟨_,(k.trans (assigned k.ok hr (by omega) (by omega) step)).mono le_rfl
      (by omega),put_same _ _ _⟩
  | left =>
    simp only [Term.space] at rb
    have k := deref (x := x) g hr (by omega) (by omega) atp.head
    refine ⟨_,k,?_⟩
    rw [put_same]
    exact harg.2.2.1.grow k.grow
  | right =>
    simp only [Term.space] at rb
    obtain ⟨n,k,h1,_⟩ := second (x := x) g hr (by omega) atp harg
    exact ⟨n,k,h1⟩
  | @seq s t a y z u v _ _ hs ht =>
    simp only [Term.space] at rb
    simp only [Term.code,List.length_append] at atp ⊢
    obtain ⟨n,k,hn⟩ := hs hr (by omega) g (by omega) harg atp.first
    obtain ⟨o,l,ho⟩ := ht hr (by omega) k.ok (by have := k.grow.hi; omega) hn atp.second
    rw [← Nat.add_assoc]
    exact ⟨o,k.trans l,ho⟩
  | @both s t a y z u v _ _ hs ht =>
    simp only [Term.space] at rb
    simp only [Term.code,List.length_cons,List.length_append] at atp ⊢
    have f := copy (x := x) g (show 3 ≤ r+1 by omega) (by omega) (by omega) atp.head
    obtain ⟨n,k,hn⟩ := hs (show 3 ≤ r+1 by omega) (by omega) f.ok
      (by have := f.grow.hi; omega) (by rw [put_same]; exact harg.grow f.grow) atp.tail.first
    have a1 := f.trans k
    have l := copy (x := x) k.ok (show 3 ≤ r+2 by omega) (by omega) (by omega) atp.tail.second.head
    obtain ⟨o,h2,ho⟩ := ht (show 3 ≤ r+2 by omega) (by omega) l.ok
      (by have := a1.grow.hi; have := l.grow.hi; omega)
      (by
        have hnr : Holds b n a (n r) := by
          rw [a1.grow.regs r (by omega) (by omega)]
          exact harg.grow a1.grow
        rw [put_same]
        exact hnr.grow l.grow)
      atp.tail.second.tail.first
    have a2 := l.trans h2
    have a3 := (a1.mono (show r ≤ r+1 by omega) le_rfl).trans
      (a2.mono (show r ≤ r+2 by omega) le_rfl)
    obtain ⟨m',e,he⟩ := makePair (x := x) h2.ok hr (by omega) atp.tail.second.tail.second
      (by have := a3.grow.hi; omega)
      (by rw [a2.grow.regs (r+1) (by omega) (by omega)];exact hn.grow a2.grow) ho
    refine ⟨m',?_,he⟩
    have done := (a3.trans e).mono le_rfl (show 1+u+(1+v)+5 ≤ u+v+7 by omega)
    simp only [finishPair,List.length_cons,List.length_nil]
    convert done using 1
    omega
  | @pos s t flag a y u ne _ hs =>
    simp only [Term.space] at rb
    simp only [Term.code,List.length_cons,List.length_append] at atp ⊢
    have := g.room
    obtain ⟨n,k,h1,h2⟩ := splitCell (x := x) g hr (by omega) atp harg
    have j1 := jnz (w := w) (x := x) atp.tail.tail.tail.head (by omega) (h1.ne g.base ne)
    obtain ⟨o,l,ho⟩ := hs hr (by omega) k.ok (by have := k.grow.hi; omega) h2
      atp.tail.tail.tail.tail.first
    have done := ((k.trans (fixed k.ok j1)).trans l).trans (fixed l.ok
      (jump atp.tail.tail.tail.tail.second.head))
    refine ⟨o,?_,ho⟩
    convert done using 1 <;> omega
  | @neg s t a y u _ ht =>
    simp only [Term.space] at rb
    simp only [Term.code,List.length_cons,List.length_append] at atp ⊢
    have := g.room
    obtain ⟨n,k,h1,h2⟩ := splitCell (x := x) g hr (by omega) atp harg
    have j1 := jz (w := w) (x := x) (m := n) atp.tail.tail.tail.head (by omega) h1
    obtain ⟨o,l,ho⟩ := ht hr (by omega) k.ok (by have := k.grow.hi; omega) h2
      atp.tail.tail.tail.tail.second.tail
    have done := ((k.trans (fixed k.ok j1)).trans l).mono le_rfl (show 3+1+u ≤ u+5 by omega)
    refine ⟨o,?_,ho⟩
    simp only [show i+1+1+1+1 = i+4 by omega] at done
    convert done using 1
    omega
  | @stop s a =>
    simp only [Term.space] at rb
    simp only [Term.code,List.length_cons,List.length_append,List.length_nil] at atp ⊢
    have := g.room
    have f := deref (x := x) g (show 3 ≤ r+1 by omega) (by omega) (by omega) atp.head
    have j1 := jz (w := w) (x := x) (m := put m (r+1) (m (m r))) atp.tail.head (by omega)
      (by rw [put_same]; exact harg.2.2.1)
    obtain ⟨n,k,h1,_⟩ := second (x := x) f.ok hr (by omega) atp.tail.tail.second.tail
      (by rw [f.grow.regs r (by omega) (by omega)]; exact harg.grow f.grow)
    have done := ((f.mono (show r ≤ r+1 by omega) le_rfl).trans (fixed f.ok j1)).trans k
    refine ⟨n,?_,h1⟩
    convert done using 1
    omega
  | @next s flag a y z u v ne _ _ hs ht =>
    have ap := atp
    simp only [Term.space] at rb
    simp only [Term.code] at ap
    have := g.room
    have f := deref (x := x) g (show 3 ≤ r+1 by omega) (by omega) (by omega) ap.head
    have j1 := jnz (w := w) (x := x) (m := put m (r+1) (m (m r))) ap.tail.head (by omega)
      (by rw [put_same]; exact harg.2.2.1.ne g.base ne)
    obtain ⟨n,k,h1⟩ := hs hr rb f.ok (by have := f.grow.hi; omega)
      (by rw [f.grow.regs r (by omega) (by omega)];exact harg.grow f.grow) ap.tail.tail.first
    have a1 := (((f.mono (show r ≤ r+1 by omega) le_rfl).trans (fixed f.ok j1)).trans k).trans
      (fixed k.ok (jump ap.tail.tail.second.head))
    obtain ⟨o,l,ho⟩ := ht hr rb k.ok (by have := a1.grow.hi; omega) h1 atp
    exact ⟨o,(a1.trans l).mono le_rfl (by omega),ho⟩

def program (s : Term) : Program :=
  .set 0 (s.space+6) :: .set 1 1 :: (s.code 3 2 ++ [.write 3])

/-- Compile a computation on the read-only input into a single RAM program.
The overhead is bounded by the register count plus a constant. -/
theorem runsTo {v : ℕ} (h : Eval x s (.num 0) (.num v) c)
    (fit : s.space + 6 + c < 2 ^ w) :
    ∃ t ≤ s.space + 6 + c, RunsTo w (program s) x [v] t := by
  let b := s.space + 6
  have hb : 5 < b := by unfold b; omega
  have fit' : b + c < 2 ^ w := fit
  have ap : At (program s) 0 (.set 0 b :: .set 1 1 :: (s.code 3 2 ++ [.write 3])) :=
    ⟨[],[],by simp [program,b],rfl⟩
  let m := put (put (fun _ => 0) 0 b) 1 1
  have g : Good w b m := by
    refine ⟨by omega,by simp [m],by simp [m],by simp [m],?_⟩
    intro i
    simp only [m,put]
    split_ifs <;> omega
  have ini : Moves w (program s) x 0 (fun _ => 0) 2 m 2 :=
    (set ap.head (by omega) (by omega)).trans (d := 1) (set ap.tail.head (by omega) (by omega))
  obtain ⟨n,k,hv⟩ := execute h (r := 3) le_rfl (by unfold b;omega) g
    (by simpa [m] using fit') (by simp [m,Holds]) ap.tail.tail.first
  obtain ⟨t,ht,eq⟩ := ini.trans k.move
  let j := 2 + (s.code 3 2).length
  let out : State := ⟨j+1,n,x,x,[v]⟩
  have step' : step w (program s) (st x j n) = some out := by
    have write : (program s)[j]? = some (.write 3) := ap.tail.tail.second.head
    change (program s)[j]?.bind _ = _
    rw [write]
    have nv : n 3 = v := hv
    simp [Instr.effect,st,out,Nat.mod_eq_of_lt (by omega : 3 < 2^w),
      Nat.mod_eq_of_lt (show v < 2^w by rw [← nv]; exact k.ok.fits 3),nv]
  have pc : out.pc = (program s).length := by simp [out,program,j];omega
  refine ⟨t+1,by omega,t+1,out,?_,?_,rfl,?_⟩
  · rw [run_add]
    change run w (program s) t (initState x) = _ at eq
    rw [eq]
    change run w (program s) 1 (st x j n) = _
    rw [run,step']
    rfl
  · simp [step,pc]
  · simp [terminalCost,pc]

end Lax715214Proofs.Machine
