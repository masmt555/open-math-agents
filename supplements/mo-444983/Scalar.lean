import Height
open Finset Young444983 YWalk YHeight
namespace YScalar
noncomputable section

theorem walks_le_factorial (k : ℕ) (μ : YoungDiagram) : walks down k μ ≤ μ.cells.card.factorial := by
  induction k generalizing μ with
  | zero => exact Nat.factorial_pos _
  | succ k ih =>
    cases h : μ.cells.card with
    | zero => rw [zero_above _ _ (by omega)];omega
    | succ n =>
      calc
        walks down (k+1) μ = ∑ ν ∈ down μ, walks down k ν := rfl
        _ ≤ ∑ _ν ∈ down μ, n.factorial := by
          apply sum_le_sum
          intro ν hν
          have he := (mem_down.mp hν).2
          simpa [show ν.cells.card=n by omega] using ih ν
        _ = (down μ).card*n.factorial := by simp
        _ ≤ (n+1)*n.factorial := Nat.mul_le_mul_right _ (by simpa [h] using down_card_le μ)
        _ = (n+1).factorial := (Nat.factorial_succ n).symm

def code (B : ℕ) (μ : YoungDiagram) : ℕ :=
  Nat.ofDigits B ((List.range (μ.cells.card+1)).map (removeWays μ))

private lemma digit_sum (B n : ℕ) (f : ℕ → ℕ) :
    Nat.ofDigits B ((List.range n).map f) = ∑ i ∈ range n, f i*B^i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,Nat.ofDigits_append,ih,sum_range_succ]
    simp [mul_comm]

theorem code_eq_sum (B : ℕ) (μ : YoungDiagram) :
    code B μ=∑ i ∈ range (μ.cells.card+1), walks down i μ*B^i := by
  rw [code,digit_sum]
  simp only [remove_eq]

theorem code_step (B : ℕ) (μ : YoungDiagram) :
    code B μ=1+B*∑ ν ∈ down μ, code B ν := by
  rw [code_eq_sum,sum_range_succ',add_comm]
  change 1*B^0+_=_
  simp only [pow_zero,mul_one]
  congr 1
  simp only [walks,pow_succ,Finset.sum_mul]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro ν hν
  rw [code_eq_sum,← (mem_down.mp hν).2,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem code_injective_on_profiles {B : ℕ} {μ ν : YoungDiagram}
    (hr : ν.cells.card=μ.cells.card) (hB : μ.cells.card.factorial < B) :
    code B μ=code B ν ↔ ∀ k, walks down k μ=walks down k ν := by
  have hd (w : YoungDiagram) (hw : w.cells.card=μ.cells.card) :
      ∀ d∈(List.range (μ.cells.card+1)).map (removeWays w), d<B := by
    intro d hd
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hd
    rw [remove_eq]
    exact (walks_le_factorial i w).trans_lt (hw ▸ hB)
  have base : 1<B := lt_of_le_of_lt (Nat.factorial_pos μ.cells.card) hB
  unfold code
  rw [hr]
  constructor
  · intro h
    have he := Nat.ofDigits_inj_of_len_eq base (by simp) (hd μ rfl) (hd ν hr) h
    intro k
    by_cases hk : k≤μ.cells.card
    · simpa [remove_eq] using (List.map_inj_left.mp he k (List.mem_range.mpr (by omega)))
    · rw [zero_above k μ (by omega),zero_above k ν (by omega)]
  · intro h
    apply congrArg (Nat.ofDigits B)
    apply List.map_congr_left
    intro k _
    simpa only [remove_eq] using h k

theorem census_scalar (μ ν : YoungDiagram) :
    (∀ k, OMA.S_mo_444983.ext μ k=OMA.S_mo_444983.ext ν k) ↔
      ν.cells.card=μ.cells.card ∧ code (μ.cells.card.factorial+2) μ=code (μ.cells.card.factorial+2) ν := by
  constructor
  · intro h
    have rank := rank_from_prefix μ ν (fun k _=>h k)
    exact ⟨rank,(code_injective_on_profiles rank (by omega)).mpr ((YInc.down_equiv up_card μ ν).mp h)⟩
  · rintro ⟨rank,eq⟩
    exact (YInc.down_equiv up_card μ ν).mpr ((code_injective_on_profiles rank (by omega)).mp eq)

def fingerprint (μ : YoungDiagram) := code (μ.cells.card.factorial+2) μ

theorem fingerprint_bounds (μ : YoungDiagram) :
    (μ.cells.card.factorial+2)^μ.cells.card ≤ fingerprint μ ∧
    fingerprint μ < (μ.cells.card.factorial+2)^(μ.cells.card+1) := by
  let n := μ.cells.card
  let B := n.factorial+2
  change B^n ≤ code B μ ∧ code B μ < B^(n+1)
  constructor
  · rw [code_eq_sum]
    calc
      B^n ≤ walks down n μ*B^n := Nat.le_mul_of_pos_left _ (positive_upto n μ (le_refl _))
      _ ≤ _ := single_le_sum (f:=fun k=>walks down k μ*B^k) (fun _ _=>Nat.zero_le _)
          (mem_range.mpr (show n<μ.cells.card+1 from Nat.lt_succ_self _))
  · unfold code
    have hd : ∀ d∈(List.range (μ.cells.card+1)).map (removeWays μ), d<B := by
      intro d h
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp h
      rw [remove_eq]
      exact (walks_le_factorial i μ).trans_lt (by dsimp [B,n]; omega)
    simpa [n] using Nat.ofDigits_lt_base_pow_length (by dsimp [B];omega : 1<B) hd

theorem fingerprint_strict_rank {μ ν : YoungDiagram} (h : μ.cells.card<ν.cells.card) :
    fingerprint μ<fingerprint ν := by
  calc
    _ < (μ.cells.card.factorial+2)^(μ.cells.card+1) := (fingerprint_bounds μ).2
    _ ≤ (ν.cells.card.factorial+2)^(μ.cells.card+1) :=
      Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.factorial_le h.le) _) _
    _ ≤ (ν.cells.card.factorial+2)^ν.cells.card := Nat.pow_le_pow_right (by omega) h
    _ ≤ _ := (fingerprint_bounds ν).1

theorem census_fingerprint (μ ν : YoungDiagram) :
    (∀ k, OMA.S_mo_444983.ext μ k=OMA.S_mo_444983.ext ν k) ↔ fingerprint μ=fingerprint ν := by
  rw [census_scalar]
  constructor
  · rintro ⟨hr,h⟩
    simpa [fingerprint,hr] using h
  · intro h
    have hr : ν.cells.card=μ.cells.card := by
      apply le_antisymm <;> by_contra! bad
      · exact (ne_of_lt (fingerprint_strict_rank bad)) h
      · exact (ne_of_lt (fingerprint_strict_rank bad)) h.symm
    exact ⟨hr,by simpa [fingerprint,hr] using h⟩

end
end YScalar
#print axioms YScalar.census_scalar
#print axioms YScalar.code_step

#print axioms YScalar.census_fingerprint
