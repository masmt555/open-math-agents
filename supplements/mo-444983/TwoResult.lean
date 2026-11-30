import TwoNumbers
import TwoShape
import Height
open Young444983 YHeight YWalk OMA.S_mo_444983
namespace YTwo
noncomputable section

lemma from_shape (k b d : ℕ) : removeWays (shape b d) k=words k b d := by
  rw [remove_eq]
  induction k generalizing b d with
  | zero => rfl
  | succ k ih => simp only [two_step,words,ih]

lemma transpose_domino : shape 1 0=(shape 0 2).transpose := by
  apply YoungDiagram.ext; ext ⟨i,j⟩
  simp only [YoungDiagram.mem_cells,YoungDiagram.mem_transpose]
  change (i,j) ∈ shape 1 0 ↔ (j,i) ∈ shape 0 2
  simp only [mem_shape]
  omega

/-- Among shapes with at most two rows and fixed area n, extension counts only
through floor(n/3)+2 already determine the shape up to transpose. -/
theorem two_reconstruct {b d B D : ℕ} (hn : 2*b+d=2*B+D)
    (h : ∀ k ≤ (2*b+d)/3+2, ext (shape b d) k=ext (shape B D) k) :
    shape B D=shape b d ∨ shape B D=(shape b d).transpose := by
  have h' := (finite_eq (shape b d) (shape B D) _).mp h
  simp only [from_shape] at h'
  rcases separate hn h' with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr transpose_domino
  · right; rw [transpose_domino,YoungDiagram.transpose_transpose]

/-- At area 3r+4, two distinct nonconjugate shapes agree on the first r
extensions, and separate at the next one. -/
theorem delayed_extensions (r : ℕ) :
    let μ := shape (r+1) (r+2)
    let ν := shape (r+2) r
    μ.cells.card=3*r+4 ∧ ν.cells.card=3*r+4 ∧ μ≠ν ∧ μ.transpose≠ν ∧
    (∀ j ≤ r, ext μ j=ext ν j) ∧ ext μ (r+1)≠ext ν (r+1) := by
  dsimp only
  have hg := delayed r
  have h := (finite_eq (shape (r+1) (r+2)) (shape (r+2) r) r).mpr
    (by simpa only [from_shape] using hg.1)
  refine ⟨by rw [shape_size];omega,by rw [shape_size];omega,?_,?_,h,?_⟩
  · intro e;have := (shape_inj.mp e).1;omega
  · intro e
    have hm : (2,0) ∈ (shape (r+1) (r+2)).transpose := by
      rw [YoungDiagram.mem_transpose];simp [mem_shape];omega
    rw [e] at hm; simp [mem_shape] at hm
  · intro he
    have h' : ∀ j ≤ r+1, ext (shape (r+1) (r+2)) j=ext (shape (r+2) r) j := by
      intro j hj; rcases le_or_gt j r with hl|hl
      · exact h j hl
      · simpa only [show j=r+1 by omega] using he
    have e := (finite_eq _ _ _).mp h' (r+1) (le_refl _)
    simp only [from_shape] at e
    omega
end
end YTwo
#print axioms YTwo.two_reconstruct
#print axioms YTwo.delayed_extensions
