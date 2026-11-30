import Diagram
import Algebra
import Walk
open Finset Young444983 YAlg
open scoped Classical
namespace YInc
noncomputable section

theorem twice {α : Type*} (s b : Finset α) (t : α → Finset α) (f : α → ℕ)
    (incl : ∀ y ∈ s, t y ⊆ b) : ∑ y ∈ s, ∑ z ∈ t y, f z =
    ∑ z ∈ b, (s.filter (fun y => z ∈ t y)).card*f z := by
  classical
  calc
    _ = ∑ y ∈ s, ∑ z ∈ b, if z ∈ t y then f z else 0 := by
      apply sum_congr rfl; intro y hy
      rw [← sum_filter]; congr 1
      ext z; simp only [mem_filter]; exact ⟨fun h=>⟨incl y hy h,h⟩,And.right⟩
    _ = ∑ z ∈ b, ∑ y ∈ s, if z ∈ t y then f z else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl; intro z _
      rw [← sum_filter]; simp

lemma step_inter (u v : YoungDiagram → Finset YoungDiagram) (x : YoungDiagram) (f : F YoungDiagram)
    (hr : ∀ y ∈ u x, ∀ z ∈ v y, z ∈ level x.cells.card)
    (ha : ∀ y z, z ∈ v y ↔ y ∈ u z) :
    op u (op v f) x = ∑ z ∈ level x.cells.card, (u x ∩ u z).card*f z := by
  classical
  change (∑ y ∈ u x, ∑ z ∈ v y, f z)=_
  rw [twice (u x) (level x.cells.card) v f (fun y hy z hz=>hr y hy z hz)]
  apply sum_congr rfl; intro z _
  congr 2
  ext y
  simp [ha]

theorem difference (hdeg : ∀ x, (up x).card=(down x).card+1) (f : F YoungDiagram) :
    op up (op down f)=op down (op up f)+f := by
  classical
  funext x
  have ra : ∀ y ∈ up x, ∀ z ∈ down y, z ∈ level x.cells.card := by
    intro y hy z hz
    rw [mem_level]
    have h₁ := (mem_up.mp hy).2; have h₂ := (mem_down.mp hz).2; omega
  have rb : ∀ y ∈ down x, ∀ z ∈ up y, z ∈ level x.cells.card := by
    intro y hy z hz
    rw [mem_level]
    have h₁ := (mem_down.mp hy).2; have h₂ := (mem_up.mp hz).2; omega
  rw [Pi.add_apply, step_inter up down x f ra (by simp),
       step_inter down up x f rb (by simp)]
  calc
    _ = ∑ z ∈ level x.cells.card, ((down x ∩ down z).card*f z + if z=x then f x else 0) := by
      apply sum_congr rfl; intro z _
      by_cases hx : z=x
      · subst z; simp [hdeg,add_mul]
      · simp [hx,common_card (Ne.symm hx)]
    _ = _ := by rw [sum_add_distrib]; simp [mem_level]

lemma iter_walk (u : YoungDiagram → Finset YoungDiagram) (i : ℕ) :
    iter (op u) i 1 = YWalk.walks u i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [←left,ih]; rfl

theorem down_equiv (hdeg : ∀ x, (up x).card=(down x).card+1) (x y : YoungDiagram) :
    (∀ i, OMA.S_mo_444983.ext x i = OMA.S_mo_444983.ext y i) ↔
    ∀ j, YWalk.walks down j x = YWalk.walks down j y := by
  have h0 : op up 1=op down 1+1 := by
    ext z; simpa [op] using hdeg z
  have h := equiv_profiles (op up) (op down) h0 (difference hdeg) x y
  have he := YWalk.source_count up (fun _ _=> mem_up)
  simpa only [iter_walk, he] using h
end
end YInc
