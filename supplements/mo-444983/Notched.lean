import Rect
open Finset YWalk
namespace Young444983
noncomputable section

def notched (a b : ℕ) : YoungDiagram := rectComplement a b (rect 1 1)

private lemma box_cover (a b : ℕ) {c d : ℕ} (hc : a ≤ c) (hd : b ≤ d) :
    rect a b ≤ rect c d := fun _ h=>rect_mem.mpr
      ⟨(rect_mem.mp h).1.trans_le hc,(rect_mem.mp h).2.trans_le hd⟩

private lemma up_empty : up ⊥={rect 1 1} := by
  ext ν
  rw [mem_up,mem_singleton]
  constructor
  · intro h
    have hc : ν.cells.card=1 := by simpa using h.2
    have le : ν ≤ rect 1 1 := by
      rintro ⟨i,j⟩ h
      have hi := YoungDiagram.mem_iff_lt_colLen.mp h
      have hj := YoungDiagram.mem_iff_lt_rowLen.mp h
      have hr : ν.rowLen i ≤ ν.cells.card := by rw [ν.rowLen_eq_card]; exact card_le_card (filter_subset _ _)
      have ht : ν.colLen j ≤ ν.cells.card := by rw [ν.colLen_eq_card]; exact card_le_card (filter_subset _ _)
      exact rect_mem.mpr ⟨by dsimp;omega,by dsimp;omega⟩
    apply YoungDiagram.ext
    exact Finset.eq_of_subset_of_card_le le (by simp [hc])
  · rintro rfl
    exact ⟨bot_le,by simp⟩

theorem down_rectangle (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    down (rect a b)={notched a b} := by
  have card_one : (down (rect a b)).card=1 := by
    have h := rect_first_counts (k:=1) ha hb
    simpa [walks,up_empty] using h
  have le : rect 1 1 ≤ rect a b := box_cover _ _ ha hb
  have s := comp_card le
  have cover : notched a b∈down (rect a b) :=
    mem_down.mpr ⟨comp_le _ _ _,by simpa [notched] using s.symm⟩
  ext μ
  exact ⟨fun h=>mem_singleton.mpr (Finset.card_le_one.mp card_one.le _ h _ cover),
    fun h=>mem_singleton.mp h ▸ cover⟩

theorem notched_shift (a b k : ℕ) (ha : 0<a) (hb : 0<b) :
    walks down (k+1) (rect a b)=walks down k (notched a b) := by
  simp [walks,down_rectangle a b ha hb]

theorem notched_swap (a b : ℕ) : (notched a b).transpose=notched b a := by
  ext ⟨i,j⟩
  change (i,j)∈(notched a b).transpose ↔ (i,j)∈notched b a
  simp only [YoungDiagram.mem_transpose,notched,comp_mem,rect_mem]
  change ((j<a ∧ i<b) ∧ ¬(a-1-j<1 ∧ b-1-i<1)) ↔ ((i<b ∧ j<a) ∧ ¬(b-1-i<1 ∧ a-1-j<1))
  tauto

theorem notched_reconstruct (a b c d : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (area : (notched a b).cells.card=(notched c d).cells.card)
    (h : ∀ k, walks down k (notched a b)=walks down k (notched c d)) :
    notched a b=notched c d ∨ notched a b=(notched c d).transpose := by
  have am := comp_card (box_cover 1 1 ha hb)
  have an := comp_card (box_cover 1 1 hc hd)
  change (rectComplement a b (rect 1 1)).cells.card=(rectComplement c d (rect 1 1)).cells.card at area
  have eq : a*b=c*d := by rw [←am,←an,area]
  have rhs : ∀ k, walks down k (rect a b)=walks down k (rect c d) := by
    intro k
    cases k with
    | zero => rfl
    | succ k => simpa only [notched_shift a b k ha hb,notched_shift c d k hc hd] using h k
  rcases rect_reconstruct ha hb hc hd eq rhs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (notched_swap _ _).symm

end
end Young444983
#print axioms Young444983.notched_reconstruct
