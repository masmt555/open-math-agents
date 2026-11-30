import Mathlib
open Finset
namespace YAlg
noncomputable section
variable {α : Type*}
abbrev F (α : Type*) := α → ℕ
abbrev Op (α : Type*) := F α →+ F α

def op (s : α → Finset α) : Op α where
  toFun f x := ∑ y ∈ s x, f y
  map_zero' := by ext; simp
  map_add' f g := by ext; simp [sum_add_distrib]

def iter (A : Op α) : ℕ → Op α
  | 0 => AddMonoidHom.id _
  | k+1 => (iter A k).comp A

lemma left (A : Op α) (k : ℕ) (f : F α) : A (iter A k f) = iter A (k+1) f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => exact ih (A f)

variable (U D : Op α) (h0 : U 1 = D 1 + 1) (hc : ∀ f, U (D f)=D (U f)+f)
include h0 hc in
theorem commute (j : ℕ) : U (iter D (j+1) 1) =
    iter D (j+2) 1 + iter D (j+1) 1 + (j+1) • iter D j 1 := by
  induction j with
  | zero =>
    change U (D 1)=D (D 1)+D 1+1 • (1 : F α)
    rw [hc,h0,map_add,one_nsmul]
  | succ j ih =>
    rw [←left D (j+1), hc, ih, map_add, map_add, map_nsmul,
      left, left, left]
    ext z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

def mixed (U D : Op α) (i j : ℕ) : F α := iter U i (iter D j 1)

include h0 in
lemma first (i : ℕ) : mixed U D (i+1) 0 = mixed U D i 1+mixed U D i 0 := by
  change iter U i (U 1)=iter U i (D 1)+iter U i 1
  rw [h0,map_add]

include h0 hc in
lemma next (i j : ℕ) : mixed U D (i+1) (j+1) =
  mixed U D i (j+2)+mixed U D i (j+1)+(j+1) • mixed U D i j := by
  unfold mixed
  change iter U i (U (iter D (j+1) 1))=_
  rw [commute U D h0 hc, map_add,map_add,map_nsmul]

include h0 hc in
theorem equiv_profiles (x y : α) :
    (∀ i, iter U i 1 x = iter U i 1 y) ↔ (∀ j, iter D j 1 x = iter D j 1 y) := by
  have hz (i : ℕ) (z : α) := congrFun (first U D h0 i) z
  have hs (i j : ℕ) (z : α) := congrFun (next U D h0 hc i j) z
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hz hs
  constructor
  · intro h
    have full (j : ℕ) : ∀ i, mixed U D i j x = mixed U D i j y := by
      induction j using Nat.twoStepInduction with
      | zero => exact h
      | one =>
        intro i
        have e : mixed U D (i+1) 0 x=mixed U D (i+1) 0 y := h _
        have e0 : mixed U D i 0 x=mixed U D i 0 y := h _
        rw [hz i x,hz i y,e0] at e
        exact Nat.add_right_cancel e
      | more j h₁ h₂ =>
        intro i
        have e := h₂ (i+1)
        rw [hs i j x,hs i j y,h₁ i,h₂ i] at e
        exact Nat.add_right_cancel (Nat.add_right_cancel e)
    exact fun j => full j 0
  · intro h
    have full (i : ℕ) : ∀ j, mixed U D i j x = mixed U D i j y := by
      induction i with
      | zero => exact h
      | succ i ih =>
        intro j
        cases j with
        | zero => rw [hz i x,hz i y,ih,ih]
        | succ j => rw [hs i j x,hs i j y,ih,ih,ih]
    exact fun i => full i 0
end
end YAlg
