import OMAStatements.S_mo_444983

namespace Young444983
open Finset
open scoped Classical
noncomputable section

def Cover (μ ν : YoungDiagram) : Prop := μ ≤ ν ∧ ν.cells.card = μ.cells.card+1

def ofCells (s : Finset (ℕ×ℕ)) : YoungDiagram := by
  classical
  exact if h : IsLowerSet (s : Set (ℕ×ℕ)) then ⟨s,h⟩ else ⊥

theorem ofCells_cells (μ : YoungDiagram) : ofCells μ.cells = μ := by
  simp [ofCells,μ.isLowerSet]

def level (n : ℕ) : Finset YoungDiagram :=
  ((range n ×ˢ range n).powerset.image ofCells).filter (fun μ => μ.cells.card=n)

theorem mem_level {μ : YoungDiagram} {n : ℕ} : μ ∈ level n ↔ μ.cells.card=n := by
  classical
  refine ⟨(fun e => (mem_filter.mp e).2),fun h=> mem_filter.mpr ⟨?_,h⟩⟩
  apply mem_image.mpr; refine ⟨μ.cells,mem_powerset.mpr ?_,ofCells_cells μ⟩
  rintro ⟨i,j⟩ hij
  have hrow : μ.rowLen i ≤ μ.cells.card := by rw [μ.rowLen_eq_card]; exact card_le_card (filter_subset _ _)
  have hcol : μ.colLen j ≤ μ.cells.card := by rw [μ.colLen_eq_card]; exact card_le_card (filter_subset _ _)
  have := YoungDiagram.mem_iff_lt_rowLen.mp hij
  have := YoungDiagram.mem_iff_lt_colLen.mp hij
  simp only [mem_product,mem_range]; omega

def up (μ : YoungDiagram) : Finset YoungDiagram := (level (μ.cells.card+1)).filter (μ≤·)
def down (μ : YoungDiagram) : Finset YoungDiagram := (level (μ.cells.card-1)).filter (fun ν => Cover ν μ)

@[simp] theorem mem_up {μ ν : YoungDiagram} : ν ∈ up μ ↔ Cover μ ν := by
  simp [up,mem_level,Cover,and_comm]
@[simp] theorem mem_down {μ ν : YoungDiagram} : ν ∈ down μ ↔ Cover ν μ := by
  simp only [down,mem_filter,mem_level]; exact ⟨And.right,fun h=>⟨by rw [h.2];omega,h⟩⟩

private theorem eq_of_le_card {μ ν : YoungDiagram} (h : μ≤ν) (hc : ν.cells.card≤μ.cells.card) : μ=ν := by
  exact YoungDiagram.ext (eq_of_subset_of_card_le h hc)

private theorem card_join_meet (μ ν : YoungDiagram) :
    (μ⊔ν).cells.card+(μ⊓ν).cells.card=μ.cells.card+ν.cells.card := by
  simpa only [YoungDiagram.cells_sup,YoungDiagram.cells_inf] using card_union_add_card_inter μ.cells ν.cells

private theorem lt_join {μ ν : YoungDiagram} (hn : μ≠ν) (he : μ.cells.card=ν.cells.card) :
    μ.cells.card<(μ⊔ν).cells.card := by
  by_contra! bad
  have e := eq_of_le_card (le_sup_left : μ≤μ⊔ν) bad
  apply hn; apply Eq.symm; apply eq_of_le_card (show ν≤μ by rw [e]; exact le_sup_right); omega

private theorem lt_meet {μ ν : YoungDiagram} (hn : μ≠ν) (he : μ.cells.card=ν.cells.card) :
    (μ⊓ν).cells.card<μ.cells.card := by have := lt_join hn he; have := card_join_meet μ ν; omega

private theorem up_pair {μ ν τ : YoungDiagram} (hn : μ≠ν) (a : Cover μ τ) (b : Cover ν τ) :
    τ=μ⊔ν ∧ μ.cells.card=ν.cells.card ∧ (μ⊔ν).cells.card=μ.cells.card+1 := by
  have he : μ.cells.card=ν.cells.card := by have := a.2;have := b.2;omega
  have hlt := lt_join hn he
  have eq : μ⊔ν=τ := eq_of_le_card (sup_le a.1 b.1) (by have := a.2;omega)
  exact ⟨eq.symm,he,eq ▸ a.2⟩

private theorem down_pair {μ ν τ : YoungDiagram} (hn : μ≠ν) (a : Cover τ μ) (b : Cover τ ν) :
    τ=μ⊓ν ∧ μ.cells.card=ν.cells.card ∧ (μ⊔ν).cells.card=μ.cells.card+1 := by
  have he : μ.cells.card=ν.cells.card := a.2.trans b.2.symm
  have hlt := lt_meet hn he
  have eq : τ=μ⊓ν := eq_of_le_card (le_inf a.1 b.1) (by have := a.2; omega)
  have := card_join_meet μ ν; have hc := a.2; rw [eq] at hc
  exact ⟨eq,he,by omega⟩

theorem common_card {μ ν : YoungDiagram} (hn : μ≠ν) :
    (up μ ∩ up ν).card=(down μ ∩ down ν).card := by
  by_cases h : μ.cells.card=ν.cells.card ∧ (μ⊔ν).cells.card=μ.cells.card+1
  · have rank := card_join_meet μ ν
    have u : up μ ∩ up ν={μ⊔ν} := by
      ext τ; simp only [mem_inter,mem_up,mem_singleton]; constructor
      · exact fun ⟨a,b⟩=>(up_pair hn a b).1
      · rintro rfl; exact ⟨⟨le_sup_left,h.2⟩,⟨le_sup_right,by omega⟩⟩
    have d : down μ ∩ down ν={μ⊓ν} := by
      ext τ; simp only [mem_inter,mem_down,mem_singleton]; constructor
      · exact fun ⟨a,b⟩=>(down_pair hn a b).1
      · rintro rfl; exact ⟨⟨inf_le_left,by omega⟩,⟨inf_le_right,by omega⟩⟩
    simp [u,d]
  · have u : up μ ∩ up ν=∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro τ ht
      obtain ⟨a,b⟩ := mem_inter.mp ht;exact h (up_pair hn (mem_up.mp a) (mem_up.mp b)).2
    have d : down μ ∩ down ν=∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro τ ht
      obtain ⟨a,b⟩ := mem_inter.mp ht;exact h (down_pair hn (mem_down.mp a) (mem_down.mp b)).2
    simp [u,d]

end
end Young444983
#print axioms Young444983.common_card
