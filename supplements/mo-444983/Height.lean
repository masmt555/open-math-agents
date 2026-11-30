import Incidence
import Corners
import Truncate
open Finset Young444983 YAlg YWalk
namespace YHeight
noncomputable section
open scoped Classical

def removeWays (μ : YoungDiagram) (k : ℕ) : ℕ :=
  {c : Fin (k+1) → YoungDiagram | c 0=μ ∧ ∀ i : Fin k,
    c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard

theorem remove_eq (μ : YoungDiagram) (k : ℕ) : removeWays μ k=walks down k μ := by
  rw [← count]
  unfold removeWays Walk
  rw [← Nat.card_coe_set_eq]
  simp only [mem_down,Cover]; rfl

theorem finite_eq (μ ν : YoungDiagram) (N : ℕ) :
    (∀ i ≤ N, OMA.S_mo_444983.ext μ i = OMA.S_mo_444983.ext ν i) ↔
    ∀ i ≤ N, removeWays μ i=removeWays ν i := by
  have h0 : op up 1=op down 1+1 := by ext z; simpa [op] using up_card z
  have h := finite_profiles (op up) (op down) h0 (YInc.difference up_card) μ ν N
  have he := source_count up (fun _ _=> mem_up)
  simpa only [YInc.iter_walk, he, remove_eq] using h

theorem zero_above (k : ℕ) (μ : YoungDiagram) (hk : μ.cells.card < k) : walks down k μ=0 := by
  induction k generalizing μ with
  | zero => omega
  | succ k ih =>
    apply sum_eq_zero
    intro ν hν
    have he := (mem_down.mp hν).2
    exact ih ν (by omega)

theorem positive_upto (k : ℕ) (μ : YoungDiagram) (hk : k ≤ μ.cells.card) : 0 < walks down k μ := by
  induction k generalizing μ with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    obtain ⟨ν,hν⟩ := down_nonempty (μ:=μ) (by omega)
    have he := (mem_down.mp hν).2
    have hp := ih ν (by omega)
    exact hp.trans_le (single_le_sum (f:=fun z => walks down k z) (fun _ _=>Nat.zero_le _) hν)

theorem support (μ : YoungDiagram) (i : ℕ) : 0 < removeWays μ i ↔ i ≤ μ.cells.card := by
  rw [remove_eq]
  refine ⟨fun h=>?_,positive_upto i μ⟩
  by_contra! hc
  rw [zero_above _ _ hc] at h
  omega

/-- One extra extension count beyond the rank of the first shape detects any rank mismatch. -/
theorem rank_from_prefix (μ ν : YoungDiagram)
    (he : ∀ k ≤ μ.cells.card+1, OMA.S_mo_444983.ext μ k = OMA.S_mo_444983.ext ν k) :
    ν.cells.card=μ.cells.card := by
  have g := (finite_eq μ ν _).mp he
  have h₁ := g μ.cells.card (by omega)
  have h₂ := g (μ.cells.card+1) (by omega)
  have hpos : 0 < removeWays μ μ.cells.card := (support ..).mpr (le_refl _)
  rw [h₁] at hpos; have ha := (support ..).mp hpos
  by_contra! ne
  have hpos' : 0 < removeWays ν (μ.cells.card+1) := (support ..).mpr (by omega)
  rw [←h₂] at hpos'; have := (support ..).mp hpos'; omega

theorem finite_test (μ ν : YoungDiagram) :
    (∀ k, OMA.S_mo_444983.ext μ k = OMA.S_mo_444983.ext ν k) ↔
    ∀ k ≤ μ.cells.card+1, OMA.S_mo_444983.ext μ k = OMA.S_mo_444983.ext ν k := by
  refine ⟨fun h k _=>h k,fun he=>?_⟩
  have rank := rank_from_prefix μ ν he
  have g := (finite_eq μ ν _).mp he
  apply (YInc.down_equiv up_card μ ν).mpr
  intro k
  by_cases hk : k ≤ μ.cells.card+1
  · simpa only [remove_eq] using g k hk
  · rw [zero_above _ _ (by omega),zero_above _ _ (by omega)]
end
end YHeight
#print axioms YHeight.finite_test
