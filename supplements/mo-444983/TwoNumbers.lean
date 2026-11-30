import Mathlib
namespace YTwo
def words : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1,b,d => (if 0<d then words k b (d-1) else 0) +
    (if 0<b then words k (b-1) (d+1) else 0)

lemma interior (k b d : ℕ) (hb : k ≤ b) (hd : k ≤ d) : words k b d=2^k := by
  induction k generalizing b d with
  | zero => rfl
  | succ k ih =>
    rw [words,if_pos (by omega),if_pos (by omega),ih _ _ (by omega) (by omega),
      ih _ _ (by omega) (by omega),pow_succ];omega

lemma lower_first (s d : ℕ) (hd : s+1 ≤ d) : words (s+1) s d+1=2^(s+1) := by
  induction s generalizing d with
  | zero => simp [words,show 0<d by omega]
  | succ s ih =>
    rw [words,if_pos (by omega),if_pos (by omega),Nat.succ_sub_one,
      interior _ _ _ (by omega) (by omega),pow_succ 2 (s+1)]
    have h := ih (d+1) (by omega);omega

lemma upper_first (s b : ℕ) (hb : s+1 ≤ b) : words (s+1) b s+1=2^(s+1) := by
  induction s generalizing b with
  | zero => simp [words,show 0<b by omega]
  | succ s ih =>
    rw [words,if_pos (by omega),if_pos (by omega),Nat.succ_sub_one,
      interior (s+1) (b-1) (s+1+1) (by omega) (by omega),pow_succ 2 (s+1)]
    have h := ih b (by omega);omega

lemma both_first (s : ℕ) : words (s+1) s s+2=2^(s+1) := by
  cases s with
  | zero => rfl
  | succ s =>
    rw [words,if_pos (by omega),if_pos (by omega),Nat.succ_sub_one,pow_succ 2 (s+1)]
    have h := lower_first s (s+1+1) (by omega)
    have g := upper_first s (s+1) (by omega);omega

lemma first_deficit (b d : ℕ) : words (min b d+1) b d<2^(min b d+1) := by
  rcases lt_trichotomy b d with h|h|h
  · rw [min_eq_left h.le]; have := lower_first b d (by omega);omega
  · subst d; rw [min_self];have := both_first b;omega
  · rw [min_eq_right h.le]; have := upper_first d b (by omega);omega

lemma lower_second (s d : ℕ) (hd : s+2≤d) : words (s+2) s d+(s+3)=2^(s+2) := by
  induction s generalizing d with
  | zero => simp [words,show 0<d by omega,show 0<d-1 by omega]
  | succ s ih =>
    rw [words,if_pos (by omega),if_pos (by omega),Nat.succ_sub_one,pow_succ 2 (s+2)]
    have h := lower_first (s+1) (d-1) (by omega)
    have g := ih (d+1) (by omega)
    change words (s+2) (s+1) (d-1)+1=2^(s+2) at h
    omega

lemma upper_second (s b : ℕ) (hb : s+2≤b) : words (s+2) b s+2=2^(s+2) := by
  induction s generalizing b with
  | zero => simp [words,show 0<b by omega,show 0<b-1 by omega]
  | succ s ih =>
    rw [words,if_pos (by omega),if_pos (by omega),Nat.succ_sub_one,pow_succ 2 (s+2)]
    have h := ih b (by omega)
    have g := interior (s+2) (b-1) (s+1+1) (by omega) (by omega);omega

lemma upper_near (s : ℕ) : words (s+2) (s+1) s+3=2^(s+2) := by
  cases s with
  | zero => rfl
  | succ s =>
    rw [words,if_pos (by omega),if_pos (by omega),Nat.succ_sub_one,Nat.succ_sub_one,pow_succ 2 (s+2)]
    have h := upper_second s (s+1+1) (by omega)
    have g := lower_first (s+1) (s+1+1) (by omega)
    change words (s+2) (s+1) (s+1+1)+1=2^(s+2) at g
    omega

theorem minimum_eq {b d B D : ℕ} (hn : 2*b+d=2*B+D)
    (h : ∀ k ≤ (2*b+d)/3+2, words k b d=words k B D) : min b d=min B D := by
  have h₁ : min b d ≤ (2*b+d)/3 := by omega
  have h₂ : min B D ≤ (2*b+d)/3 := by omega
  by_contra! he
  rcases lt_or_gt_of_ne he with hlt|hlt
  · have e := h (min b d+1) (by omega)
    rw [interior _ B D (by omega) (by omega)] at e
    have := first_deficit b d;omega
  · have e := h (min B D+1) (by omega)
    rw [interior _ b d (by omega) (by omega)] at e
    have := first_deficit B D;omega

lemma smaller {b d B D : ℕ} (hn : 2*b+d=2*B+D) (hB : b<B)
    (h : ∀ k ≤ (2*b+d)/3+2, words k b d=words k B D) : b=0 ∧ d=2 ∧ B=1 ∧ D=0 := by
  have hm := minimum_eq hn h
  have hD : D=b := by omega
  subst D
  have he := h (b+2) (by omega)
  have hl := lower_second b d (by omega)
  by_cases hnear : B=b+1
  · subst B; have hu := upper_near b; omega
  · have hu := upper_second b B (by omega);omega

theorem separate {b d B D : ℕ} (hn : 2*b+d=2*B+D)
    (h : ∀ k ≤ (2*b+d)/3+2, words k b d=words k B D) :
    (b=B ∧ d=D) ∨ (b=0 ∧ d=2 ∧ B=1 ∧ D=0) ∨ (B=0 ∧ D=2 ∧ b=1 ∧ d=0) := by
  rcases lt_trichotomy b B with hlt|he|hlt
  · exact Or.inr (Or.inl (smaller hn hlt h))
  · exact Or.inl ⟨he,by omega⟩
  · exact Or.inr (Or.inr (smaller hn.symm hlt (fun k hk=>(h k (by omega)).symm)))

theorem delayed (r : ℕ) : (∀ j ≤ r, words j (r+1) (r+2) = words j (r+2) r) ∧
    words (r+1) (r+2) r + 1 = words (r+1) (r+1) (r+2) := by
  constructor
  · intro j hj; rw [interior _ _ _ (by omega) (by omega), interior _ _ _ (by omega) (by omega)]
  · rw [interior (r+1) (r+1) (r+2) (by omega) (by omega)];exact upper_first r _ (by omega)
end YTwo
#print axioms YTwo.separate
#print axioms YTwo.delayed
