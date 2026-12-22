import Lax334601Proofs.Calculus

namespace Lax334601Proofs.Machine
open Lax808846.Ram Lax808846.RamComputes
open Budget
variable {α β γ : Type} {X : Context α} {Y : Context β} {Z : Context γ}
  {f g : α → ℕ} {u v : α → List ℕ} {r j : ℕ}

theorem op_bound (op : Op) {i j b c : ℕ} (hi : i ≤ b) (hj : j ≤ c) :
    op.fn i j ≤ b+c+b*c := by
  have := Nat.mul_le_mul hi hj
  have := Nat.div_le_self i j
  cases op <;> simp only [Op.fn] <;> omega

theorem Does.bin (hf : Does X f u) (hg : Does X g v) (op : Op) :
    Does X (fun a => op.fn (f a) (g a)) (fun a => u a ++ v a) := by
  intro r hr
  obtain ⟨B,q,hq⟩ := hf r hr
  obtain ⟨C,l,hl⟩ := hg (r+1) (by omega)
  let code : Code := fun pc => q pc ++ (l (pc + (q pc).length) ++ [op.instr r r (r+1)])
  refine ⟨B +ᵇ C +ᵇ B *ᵇ C +ᵇ num (r+2),code,⟨?_,?_⟩⟩
  · intro a
    exact (op_bound op (hq.value a) (hl.value a)).trans (Nat.le_add_right _ _)
  intro a w hw p pc atq m y hm
  simp only [plus,times,num] at hw ⊢
  unfold code at atq
  obtain ⟨m₁,t₁,e₁,k₁⟩ := hq.run a w (by omega) p pc atq.left m y hm
  obtain ⟨m₂,t₂,e₂,k₂⟩ := hl.run a w (by omega) p _ atq.right.left m₁ (y ++ u a)
    (X.keep hm (k₁.shrink hr))
  have b := op_bound op (hq.value a) (hl.value a)
  have he : op.fn (m₂ r) (m₂ (r+1)) = op.fn (f a) (g a) := by rw [k₂ r (by omega),e₁,e₂]
  have t₃ := arith_eq (x := X.input a) (y := y ++ u a ++ v a) op atq.right.right.head
    (show r < 2^w by omega) (by omega) (by omega) he (by omega)
  refine ⟨put m₂ r _,?_,put_here _ _ _,(k₁.trans (k₂.shrink (by omega))).trans (preserves_put _ _ _)⟩
  simp only [code,List.length_append,← Nat.add_assoc,← List.append_assoc]
  exact ((t₁.thenDo t₂).thenDo t₃).weaken (by omega)

theorem Calc.add (hf : Calc X f) (hg : Calc X g) : Calc X (fun a => f a + g a) :=
  Does.bin hf hg .plus

theorem Calc.sub (hf : Calc X f) (hg : Calc X g) : Calc X (fun a => f a - g a) :=
  Does.bin hf hg .minus

theorem Calc.mul (hf : Calc X f) (hg : Calc X g) : Calc X (fun a => f a * g a) :=
  Does.bin hf hg .times

theorem Calc.div (hf : Calc X f) (hg : Calc X g) : Calc X (fun a => f a / g a) :=
  Does.bin hf hg .quot

theorem Calc.mod (hf : Calc X f) (hg : Calc X g) : Calc X (fun a => f a % g a) :=
  (hf.sub (hg.mul (hf.div hg))).congr (fun _ => Nat.mod_eq_sub_mul_div.symm)

theorem Print.append (hu : Print X u) (hv : Print X v) : Print X (fun a => u a ++ v a) := by
  obtain ⟨f,hf⟩ := hu
  obtain ⟨g,hg⟩ := hv
  exact ⟨_,hf.bin hg .plus⟩

theorem Calc.emit (hf : Calc X f) : Print X (fun a => [f a]) := by
  refine ⟨f,?_⟩
  intro r hr
  obtain ⟨B,q,hq⟩ := hf r hr
  refine ⟨B +ᵇ num (r+1),fun pc => q pc ++ [.write r],
    ⟨fun a => (hq.value a).trans (Nat.le_add_right _ _),?_⟩⟩
  intro a w hw p pc atq m y hm
  simp only [plus,num] at hw ⊢
  obtain ⟨m',t,eq,keep⟩ := hq.run a w (by omega) p pc atq.left m y hm
  rw [List.append_nil] at t
  refine ⟨m',?_,eq,keep⟩
  rw [List.length_append,← Nat.add_assoc]
  apply Travel.weaken (i := B.val (X.size a)+1) _ (by omega)
  apply t.thenDo
  apply tick atq.right.head
  have sm := hq.value a
  simp [Instr.effect,state,Nat.mod_eq_of_lt (show r < 2^w by omega),eq,
    Nat.mod_eq_of_lt (show f a < 2^w by omega)]

theorem Calc.input (hf : Calc X f) :
    Calc X (fun a => word (X.input a) (f a)) := by
  intro r hr
  obtain ⟨B,q,hq⟩ := (hf.add (Calc.const X 1)) r hr
  refine ⟨B +ᵇ num (r+1),fun pc => q pc ++ [.inputLoad r r],⟨?_,?_⟩⟩
  · intro a
    have := X.bit a (f a)
    simp only [plus,num]
    omega
  intro a w hw p pc atq m y hm
  simp only [plus,num] at hw ⊢
  obtain ⟨m',t,eq,keep⟩ := hq.run a w (by omega) p pc atq.left m y hm
  refine ⟨put m' r (word (X.input a) (f a)),?_,put_here _ _ _,keep.trans (preserves_put _ _ _)⟩
  rw [List.length_append,← Nat.add_assoc]
  apply Travel.weaken (i := B.val (X.size a)+1) _ (by omega)
  apply t.thenDo
  apply tick atq.right.head
  have sm := hq.value a
  have bit := X.bit a (f a)
  have hc := storeWord m' (show r < 2^w by omega)
    (show word (X.input a) (f a) < 2^w by omega)
  unfold word at hc ⊢
  simp [Instr.effect,state,Nat.mod_eq_of_lt (show r < 2^w by omega),eq,
    Nat.mod_eq_of_lt (show f a + 1 < 2^w by omega),hc]

end Lax334601Proofs.Machine
