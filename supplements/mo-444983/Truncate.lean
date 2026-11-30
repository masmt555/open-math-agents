import Algebra
namespace YAlg
variable {α : Type*} (U D : Op α) (h0 : U 1 = D 1+1) (hc : ∀ f, U (D f)=D (U f)+f)
include h0 hc in
theorem finite_profiles (x y : α) (N : ℕ) :
    (∀ i ≤ N, iter U i 1 x = iter U i 1 y) ↔ (∀ j ≤ N, iter D j 1 x = iter D j 1 y) := by
  have hz (i : ℕ) (z : α) := congrFun (first U D h0 i) z
  have hs (i j : ℕ) (z : α) := congrFun (next U D h0 hc i j) z
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hz hs
  constructor
  · intro h
    have full (j : ℕ) : ∀ i, i+j ≤ N → mixed U D i j x = mixed U D i j y := by
      induction j using Nat.twoStepInduction with
      | zero => intro i hi; exact h i (by omega)
      | one =>
        intro i hi
        have e : mixed U D (i+1) 0 x=mixed U D (i+1) 0 y := h _ (by omega)
        have e0 : mixed U D i 0 x=mixed U D i 0 y := h _ (by omega)
        rw [hz i x,hz i y,e0] at e
        exact Nat.add_right_cancel e
      | more j h₁ h₂ =>
        intro i hi
        have e := h₂ (i+1) (by omega)
        rw [hs i j x,hs i j y,h₁ i (by omega),h₂ i (by omega)] at e
        exact Nat.add_right_cancel (Nat.add_right_cancel e)
    exact fun j hj => full j 0 (by omega)
  · intro h
    have full (i : ℕ) : ∀ j, i+j ≤ N → mixed U D i j x = mixed U D i j y := by
      induction i with
      | zero => intro i hi; exact h i (by omega)
      | succ i ih =>
        intro j hj
        cases j with
        | zero => rw [hz i x,hz i y,ih 1 (by omega),ih 0 (by omega)]
        | succ j => rw [hs i j x,hs i j y,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]
    exact fun i hi => full i 0 (by omega)
end YAlg
