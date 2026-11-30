import OMAStatements.S_mo_444983
open Finset
namespace YWalk
noncomputable section
variable {α : Type*}

def Walk (u : α → Finset α) (x : α) (k : ℕ) :=
  {c : Fin (k+1) → α // c 0=x ∧ ∀ i : Fin k, c i.succ ∈ u (c i.castSucc)}

def decompose (u : α → Finset α) (x : α) (k : ℕ) :
    Walk u x (k+1) ≃ (y : ↥(u x)) × Walk u y.val k where
  toFun c := ⟨⟨c.val (Fin.succ 0), by
      have h := c.property.2 0
      simpa [c.property.1] using h⟩,
    ⟨Fin.tail c.val, rfl, fun i => c.property.2 i.succ⟩⟩
  invFun z := ⟨Fin.cons x z.2.val, Fin.cons_zero .., by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change z.2.val 0 ∈ u x
      rw [z.2.property.1]; exact z.1.property
    · exact z.2.property.2 j⟩
  left_inv c := by
    apply Subtype.ext; funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact c.property.1.symm
    · rfl
  right_inv z := by
    rcases z with ⟨⟨y,hy⟩,⟨c,hyc,hc⟩⟩
    change c 0 = y at hyc
    subst y
    rfl

def nilEquiv (u : α → Finset α) (x : α) : Walk u x 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨fun _ => x, rfl, Fin.elim0⟩
  left_inv c := by
    apply Subtype.ext; funext i; fin_cases i; exact c.property.1.symm
  right_inv _ := rfl

def walks (u : α → Finset α) : ℕ → α → ℕ
  | 0, _ => 1
  | k+1, x => ∑ y ∈ u x, walks u k y

theorem finite_walk (u : α → Finset α) (k : ℕ) (x : α) : Finite (Walk u x k) := by
  induction k generalizing x with
  | zero => exact Finite.of_equiv Unit (nilEquiv u x).symm
  | succ k ih =>
    letI (y : ↥(u x)) : Finite (Walk u y.val k) := ih _
    exact Finite.of_equiv _ (decompose u x k).symm

theorem count (u : α → Finset α) (k : ℕ) (x : α) : Nat.card (Walk u x k)=walks u k x := by
  classical
  induction k generalizing x with
  | zero => rw [Nat.card_congr (nilEquiv u x)]; simp [walks]
  | succ k ih =>
    letI (y : ↥(u x)) : Finite (Walk u y.val k) := finite_walk u k _
    rw [Nat.card_congr (decompose u x k), Nat.card_sigma]
    simp only [ih, walks, Finset.sum_coe_sort]

theorem source_count (u : YoungDiagram → Finset YoungDiagram)
    (h : ∀ x y, y ∈ u x ↔ x ≤ y ∧ y.cells.card=x.cells.card+1) (k : ℕ) (x : YoungDiagram) :
    OMA.S_mo_444983.ext x k = walks u k x := by
  rw [← count]
  unfold OMA.S_mo_444983.ext Walk
  rw [← Nat.card_coe_set_eq]
  simp only [h]; rfl

end
end YWalk
