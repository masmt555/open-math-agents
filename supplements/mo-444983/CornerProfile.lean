import Corners
import Walk
namespace Young444983
open Finset
open scoped Classical
noncomputable section

theorem shrink_rowLen (μ : YoungDiagram) {i : ℕ} (hi : i∈drops μ) (j : ℕ) :
    (shrink μ i).rowLen j=if j=i then μ.rowLen j-1 else μ.rowLen j := by
  have cut := (drop_iff μ i).mp hi
  apply eq_of_forall_lt_iff;intro k;rw [←YoungDiagram.mem_iff_lt_rowLen]
  change (j,k)∈(shrink μ i).cells ↔ _
  rw [shrink_cells μ hi]
  simp only [mem_erase,YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_rowLen,delCell,ne_eq,Prod.mk.injEq]
  split_ifs with eq
  · subst j;omega
  · omega

def horizontalUnit (μ : YoungDiagram) (i : ℕ) : Prop := μ.rowLen i=μ.rowLen (i+1)+1

def verticalUnit (μ : YoungDiagram) (i : ℕ) : Prop := i=0 ∨ μ.rowLen i<μ.rowLen (i-1)

private theorem changed_drop (μ : YoungDiagram) {i : ℕ} (hi : i∈drops μ) (j : ℕ) :
    j∈drops (shrink μ i) ↔ (j∈drops μ ∧ j≠i) ∨ (j=i ∧ ¬horizontalUnit μ i) ∨
    (j+1=i ∧ μ.rowLen j=μ.rowLen i) := by
  rw [drop_iff,shrink_rowLen μ hi,shrink_rowLen μ hi,drop_iff];unfold horizontalUnit
  have H:= (drop_iff μ i).mp hi
  have le:= μ.rowLen_anti j (j+1) (Nat.le_succ j)
  split_ifs with a b b <;> first | omega | (subst i;omega)

private theorem drops_shrink (μ : YoungDiagram) {i : ℕ} (hi : i∈drops μ) :
    drops (shrink μ i) =
    let keep := if horizontalUnit μ i then (drops μ).erase i else drops μ
    if verticalUnit μ i then keep else insert (i-1) keep := by
  classical
  ext j
  have prev : (j+1=i ∧ μ.rowLen j=μ.rowLen i) ↔ (j=i-1 ∧ ¬verticalUnit μ i) := by
    unfold verticalUnit
    constructor
    · rintro ⟨e,hh⟩;subst i; simp [hh]
    · rintro ⟨rfl,hh⟩;have le := μ.rowLen_anti (i-1) i (by omega);omega
  have kept : ((j∈drops μ ∧ j≠i) ∨ (j=i ∧ ¬horizontalUnit μ i)) ↔
      j∈(if horizontalUnit μ i then (drops μ).erase i else drops μ) := by
    by_cases h : horizontalUnit μ i
    · simp [h,and_comm]
    · simp only [h,if_false,not_false_eq_true,and_true]
      by_cases eq : j=i
      · subst j; simp [hi]
      · simp [eq]
  rw [changed_drop μ hi,prev,←or_assoc,kept]
  by_cases v : verticalUnit μ i <;> simp [v,or_comm]

private theorem single_corner_change (μ : YoungDiagram) {i : ℕ} (hi : i∈drops μ) :
    (drops (shrink μ i)).card + (if horizontalUnit μ i then 1 else 0) +
      (if verticalUnit μ i then 1 else 0) = (drops μ).card+1 := by
  classical
  rw [drops_shrink μ hi];dsimp only
  have fr (v : ¬verticalUnit μ i) : i-1∉drops μ := by
    rw [drop_iff];unfold verticalUnit at v
    have ii : i-1+1=i := by omega
    rw [ii];omega
  by_cases h : horizontalUnit μ i <;> by_cases v : verticalUnit μ i <;>
    simp only [h,v,if_true,if_false,card_insert_of_notMem,fr,not_false_eq_true,add_zero,add_assoc] <;>
    first | rfl | omega | (have hE := card_erase_add_one hi;omega) |
      (rw [card_insert_of_notMem (fun e => fr v (mem_of_mem_erase e))];have hE:=card_erase_add_one hi;omega)

private theorem indicator (s : Finset ℕ) (p : ℕ→Prop) [DecidablePred p] :
    (∑ i∈s, if p i then 1 else 0)=(s.filter p).card := by rw [←sum_filter];simp

theorem second_profile (μ : YoungDiagram) :
    YWalk.walks down 2 μ + ((drops μ).filter (horizontalUnit μ)).card +
      ((drops μ).filter (verticalUnit μ)).card = (down μ).card*((down μ).card+1) := by
  classical
  have path : YWalk.walks down 2 μ=∑ i∈drops μ,(drops (shrink μ i)).card := by
    change (∑ ν∈down μ, ∑ z∈down ν, (1:ℕ))=_
    simp only [sum_const,smul_eq_mul,mul_one]
    symm;apply sum_bij (fun i _=>shrink μ i)
    · exact fun _ hi=>shrink_down μ hi
    · exact fun _ hi _ hj eq=>shrink_inj μ hi hj eq
    · intro ν h;obtain ⟨i,hi,eq⟩:=shrink_surj μ h;exact ⟨i,hi,eq⟩
    · intro i _;exact card_drops _
  rw [path,←indicator,←indicator,←sum_add_distrib,←sum_add_distrib,←card_drops]
  calc
    _ = ∑ _i ∈ drops μ, ((drops μ).card+1) := sum_congr rfl (fun _ hi=>single_corner_change μ hi)
    _ = _ := by simp

end
end Young444983
#print axioms Young444983.second_profile
