import TerminalShape
import Families
open Finset YWalk YHeight
namespace Young444983
noncomputable section
open scoped Classical

theorem square_iff {μ : YoungDiagram} : rect 2 2 ≤ μ ↔ (1,1)∈μ := by
  constructor
  · intro le;exact le (by simp)
  · intro h
    rintro ⟨i,j⟩ mem
    obtain ⟨hi,hj⟩:=rect_mem.mp mem
    exact μ.up_left_mem (by dsimp at hi;omega) (by dsimp at hj;omega) h

theorem hook_has_no_square (a b : ℕ) : ¬ rect 2 2 ≤ hook a b := by
  rw [square_iff,hook_mem]
  simp

theorem exists_hook_of_no_square {μ : YoungDiagram} (pos : 0<μ.cells.card)
    (absent : ¬rect 2 2≤μ) : ∃ a b : ℕ, μ=hook a b := by
  obtain ⟨⟨i,j⟩,z⟩:=card_pos.mp pos
  have corner : (0,0)∈μ := μ.up_left_mem (Nat.zero_le i) (Nat.zero_le j) z
  have row : 0<μ.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp corner
  have col : 0<μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp corner
  refine ⟨μ.rowLen 0-1,μ.colLen 0-1,?_⟩
  ext ⟨x,y⟩
  change (x,y)∈μ ↔ (x,y)∈hook _ _
  rw [hook_mem]
  constructor
  · intro mem
    by_cases ex : x=0
    · subst x;exact Or.inl ⟨rfl,by have := YoungDiagram.mem_iff_lt_rowLen.mp mem;omega⟩
    · have ey : y=0 := by
        by_contra ne
        exact absent (square_iff.mpr (μ.up_left_mem (by omega) (by omega) mem))
      subst y;exact Or.inr ⟨rfl,by have := YoungDiagram.mem_iff_lt_colLen.mp mem;omega⟩
  · rintro (⟨rfl,hh⟩|⟨rfl,hh⟩)
    · exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    · exact YoungDiagram.mem_iff_lt_colLen.mpr (by omega)

private theorem square_shrink : notched 2 2=hook 1 1 := by
  ext ⟨i,j⟩
  change (i,j)∈notched 2 2 ↔ (i,j)∈hook 1 1
  rw [notched,comp_mem,rect_mem,hook_mem,rect_mem]
  change (i<2 ∧ j<2) ∧ ¬(2-1-i<1 ∧ 2-1-j<1) ↔ _
  omega

private theorem hook_zero (a b : ℕ) : walks down 0 (hook a b)=1 := rfl

theorem square_detector_base (μ : YoungDiagram) (sz : μ.cells.card=(rect 2 2).cells.card) :
    walks down 2 μ+1=2*walks down 1 μ+(if μ=rect 2 2 then 1 else 0) := by
  by_cases inside : rect 2 2≤μ
  · have eq : μ=rect 2 2 := (YoungDiagram.ext (eq_of_subset_of_card_le inside sz.le)).symm
    subst μ
    have h1 : walks down 1 (rect 2 2)=walks down 0 (hook 1 1) := by
      simpa only [square_shrink] using notched_shift 2 2 0 (by decide) (by decide)
    have h2 : walks down 2 (rect 2 2)=walks down 1 (hook 1 1) := by
      simpa only [square_shrink] using notched_shift 2 2 1 (by decide) (by decide)
    rw [h1,h2]
    norm_num [hook_step, hook_zero]
  · rw [if_neg (fun eq=>inside (le_of_eq eq.symm))]
    obtain ⟨a,b,rfl⟩ := exists_hook_of_no_square (μ:=μ) (by simp [sz]) inside
    simp at sz
    have ab : a+b=3 := by omega
    have ha : a≤3 := by omega
    have hb : b≤3 := by omega
    interval_cases a <;> interval_cases b <;> first | omega |
      norm_num [hook_step,hook_horizontal_step,hook_vertical_step,hook_zero]

theorem arbitrary_hook_reconstruct (a b : ℕ) (ν : YoungDiagram)
    (he : ∀ k ≤ (hook a b).cells.card+1,
      OMA.S_mo_444983.ext (hook a b) k = OMA.S_mo_444983.ext ν k) :
    ν=hook a b ∨ ν=(hook a b).transpose := by
  have eq := (finite_test ..).mpr he
  have area := rank_from_prefix _ _ he
  have prof := (YInc.down_equiv up_card _ _).mp eq
  have detection := endpoint_le_iff_of_profiles (rect 2 2) square_detector_base _ _ area.symm prof
  have absent := fun h=>hook_has_no_square a b (detection.mpr h)
  obtain ⟨c,d,shape⟩:=exists_hook_of_no_square (μ:=ν) (by rw [area,hook_card];omega) absent
  subst ν
  exact hook_from_extensions a b c d he

end
end Young444983
#print axioms Young444983.square_detector_base
#print axioms Young444983.arbitrary_hook_reconstruct
