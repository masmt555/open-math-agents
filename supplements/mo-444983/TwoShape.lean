import Corners
import Walk
namespace YTwo
open Young444983 Finset
open scoped Classical
noncomputable section

def shape (b d : ℕ) : YoungDiagram where
  cells := (({0}:Finset ℕ) ×ˢ range (b+d)) ∪ (({1}:Finset ℕ) ×ˢ range b)
  isLowerSet := by
    rintro ⟨l,k⟩ ⟨x,y⟩ hxy htop
    simp only [coe_union,coe_product,coe_singleton,Set.mem_union,Set.mem_prod,Set.mem_singleton_iff,mem_coe,mem_range] at *
    have hx := hxy.1; have hy := hxy.2;omega

@[simp] theorem mem_shape {b d i j : ℕ} : (i,j)∈shape b d ↔ i=0 ∧ j<b+d ∨ i=1 ∧ j<b := by
  change (i,j)∈(_∪_ : Finset (ℕ×ℕ)) ↔ _;simp;omega

theorem shape_size (b d : ℕ) : (shape b d).cells.card=2*b+d := by
  change (_∪_ : Finset (ℕ×ℕ)).card=_
  rw [card_union_of_disjoint (by apply disjoint_left.mpr; rintro ⟨i,j⟩ h1 h2; simp at h1 h2;omega)]
  simp;omega

theorem row_shape (b d i : ℕ) : (shape b d).rowLen i = if i=0 then b+d else if i=1 then b else 0 := by
  apply eq_of_forall_lt_iff;intro j; rw [←YoungDiagram.mem_iff_lt_rowLen,mem_shape];split_ifs <;> omega

theorem shape_inj {b d B D : ℕ} : shape b d=shape B D ↔ b=B ∧ d=D := by
  constructor
  · intro e;have e0 := congrArg (fun μ:YoungDiagram=>μ.rowLen 0) e
    have e1 := congrArg (fun μ:YoungDiagram=>μ.rowLen 1) e
    simp only [row_shape, if_true,zero_ne_one,one_ne_zero,if_false] at e0 e1;omega
  · rintro ⟨rfl,rfl⟩;rfl

private theorem erase_zero {b d : ℕ} (hd:0<d) :
    (shape b d).cells.erase (0,b+d-1)=(shape b (d-1)).cells := by
  apply Finset.ext; rintro ⟨i,j⟩; simp only [mem_erase,YoungDiagram.mem_cells,mem_shape,ne_eq,Prod.mk.injEq]; omega

private theorem erase_one {b d : ℕ} (hb:0<b) :
    (shape b d).cells.erase (1,b-1)=(shape (b-1) (d+1)).cells := by
  apply Finset.ext; rintro ⟨i,j⟩; simp only [mem_erase,YoungDiagram.mem_cells,mem_shape,ne_eq,Prod.mk.injEq]; omega

theorem down_shape (b d : ℕ) : down (shape b d)=
    (if 0<d then {shape b (d-1)} else ∅) ∪ (if 0<b then {shape (b-1) (d+1)} else ∅) := by
  ext μ;rw [down_erase_iff,mem_union]
  constructor
  · rintro ⟨i,lt,eq⟩;rcases i with _|i
    · have hd : 0<d := by simpa [row_shape] using lt
      rw [row_shape] at eq;simp only [if_true] at eq
      left;rw [if_pos hd,mem_singleton];exact YoungDiagram.ext (eq.trans (erase_zero hd))
    · rcases i with _|i
      · have hb : 0<b := by simpa [row_shape] using lt
        rw [row_shape] at eq;norm_num only [one_ne_zero,if_false,if_true] at eq
        right;rw [if_pos hb,mem_singleton];exact YoungDiagram.ext (eq.trans (erase_one hb))
      · simp [row_shape] at lt
  · rintro (h|h)
    · split_ifs at h with hd
      · obtain rfl:=mem_singleton.mp h;exact ⟨0,by simp [row_shape]; omega,by simpa [row_shape] using (erase_zero hd).symm⟩
      · simp at h
    · split_ifs at h with hb
      · obtain rfl:=mem_singleton.mp h;exact ⟨1,by simpa [row_shape] using hb,by simpa [row_shape] using (erase_one hb).symm⟩
      · simp at h

theorem two_step (k b d : ℕ) : YWalk.walks down (k+1) (shape b d)=
    (if 0<d then YWalk.walks down k (shape b (d-1)) else 0) +
    (if 0<b then YWalk.walks down k (shape (b-1) (d+1)) else 0) := by
  rw [YWalk.walks,down_shape]
  split_ifs with hd hb hb
  · have ne : shape b (d-1) ≠ shape (b-1) (d+1) := by intro e;have := (shape_inj.mp e).1;omega
    simp [ne]
  · simp
  · simp
  · simp

end
end YTwo
#print axioms YTwo.shape_size
#print axioms YTwo.shape_inj
#print axioms YTwo.two_step
