import Hook
import Height
open Finset YWalk
namespace Young444983
noncomputable section
open scoped Classical

/-- While removing cells, a chosen lower diagram may be kept until it is reached. -/
theorem down_above {τ μ : YoungDiagram} (le : τ≤μ) (sz : τ.cells.card<μ.cells.card) :
    ∃ ν∈down μ, τ≤ν := by
  obtain ⟨c,mc,nc⟩ := Finset.not_subset.mp
    (show ¬μ.cells⊆τ.cells from fun h=>sz.not_ge (card_le_card h))
  obtain ⟨d,cd,md⟩ := μ.cells.exists_le_maximal mc
  have nd : d∉τ.cells := fun h=>nc (τ.isLowerSet cd h)
  let ν : YoungDiagram := ⟨μ.cells.erase d, by
    intro x y yx hx
    change x∈μ.cells.erase d at hx
    change y∈μ.cells.erase d
    obtain ⟨ne,mem⟩ := mem_erase.mp hx
    refine mem_erase.mpr ⟨?_,μ.isLowerSet yx mem⟩
    rintro rfl
    exact ne (le_antisymm (md.2 mem yx) yx)⟩
  refine ⟨ν,mem_down.mpr ⟨erase_subset ..,(card_erase_add_one md.1).symm⟩,?_⟩
  intro x hx
  exact mem_erase.mpr ⟨fun e=>nd (e ▸ hx),le hx⟩

/-- Ordered deletion chains stopped when the chosen endpoint is reached. -/
def terminalPaths (target : YoungDiagram) : ℕ → YoungDiagram → ℕ
  | 0, μ => if μ=target then 1 else 0
  | k+1, μ => ∑ ν∈down μ, terminalPaths target k ν

theorem terminalPaths_pos_iff (target μ : YoungDiagram) (k : ℕ)
    (sz : μ.cells.card=target.cells.card+k) :
    0<terminalPaths target k μ ↔ target≤μ := by
  induction k generalizing μ with
  | zero =>
    simp only [Nat.add_zero] at sz
    by_cases eq : μ=target
    · simp [terminalPaths,eq]
    · simp only [terminalPaths,if_neg eq,lt_self_iff_false, false_iff]
      exact fun le=>eq (YoungDiagram.ext (eq_of_subset_of_card_le le sz.le)).symm
  | succ k ih =>
    change 0<∑ ν∈down μ, terminalPaths target k ν ↔ _
    constructor
    · intro h
      obtain ⟨ν,hm,positive⟩ := (sum_pos_iff_of_nonneg fun _ _=>Nat.zero_le _).mp h
      have e := (mem_down.mp hm).2
      exact ((ih _ (by omega)).mp positive).trans (mem_down.mp hm).1
    · intro le
      obtain ⟨ν,hm,nle⟩:=down_above le (by omega)
      have e := (mem_down.mp hm).2
      exact (sum_pos_iff_of_nonneg fun _ _=>Nat.zero_le _).mpr ⟨ν,hm,(ih _ (by omega)).mpr nle⟩

/-- A linear identity on one level is inherited by the corresponding terminal path count
on all later levels. The equality is written in naturals without subtraction. -/
theorem propagate_second_difference (target : YoungDiagram)
    (base : ∀ μ : YoungDiagram, μ.cells.card=target.cells.card →
      walks down 2 μ+1=2*walks down 1 μ+(if μ=target then 1 else 0)) (k : ℕ)
    {μ : YoungDiagram} (sz : μ.cells.card=target.cells.card+k) :
    walks down (k+2) μ + walks down k μ =
      2*walks down (k+1) μ + terminalPaths target k μ := by
  induction k generalizing μ with
  | zero => simpa [terminalPaths,walks] using base μ (by omega)
  | succ k ih =>
    change (∑ ν∈down μ, walks down (k+2) ν) + (∑ ν∈down μ, walks down k ν) =
      2*(∑ ν∈down μ, walks down (k+1) ν) + ∑ ν∈down μ, terminalPaths target k ν
    rw [Finset.mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro ν hm
    have e := (mem_down.mp hm).2
    exact ih (by omega)

theorem endpoint_le_iff_of_profiles (target : YoungDiagram)
    (base : ∀ μ : YoungDiagram, μ.cells.card=target.cells.card →
      walks down 2 μ+1=2*walks down 1 μ+(if μ=target then 1 else 0))
    (μ ν : YoungDiagram) (size : μ.cells.card=ν.cells.card)
    (prof : ∀ k, walks down k μ=walks down k ν) : target≤μ ↔ target≤ν := by
  by_cases small : μ.cells.card<target.cells.card
  · have hm : ¬target≤μ := fun h=>small.not_ge (card_le_card h)
    have hn : ¬target≤ν := fun h=>small.not_ge (size ▸ card_le_card h)
    simp [hm,hn]
  let k := μ.cells.card-target.cells.card
  have hm : μ.cells.card=target.cells.card+k := by dsimp [k];omega
  have hn : ν.cells.card=target.cells.card+k := size ▸ hm
  have f := propagate_second_difference target base k hm
  have g := propagate_second_difference target base k hn
  simp only [prof] at f
  have eq : terminalPaths target k μ=terminalPaths target k ν := by omega
  rw [←terminalPaths_pos_iff target μ k hm,←terminalPaths_pos_iff target ν k hn,eq]

end
end Young444983
#print axioms Young444983.propagate_second_difference
#print axioms Young444983.terminalPaths_pos_iff
#print axioms Young444983.endpoint_le_iff_of_profiles
