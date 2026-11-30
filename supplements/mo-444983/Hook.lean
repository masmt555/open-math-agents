import Notched
open Finset YWalk
namespace Young444983
noncomputable section
open scoped Classical

/-- A hook with a boxes to the right and b boxes below the common corner. -/
def hook (a b : ℕ) : YoungDiagram := rect 1 (a+1) ⊔ rect (b+1) 1

theorem hook_mem {a b i j : ℕ} :
    (i,j)∈hook a b ↔ (i=0 ∧ j≤a) ∨ (j=0 ∧ i≤b) := by
  simp only [hook,YoungDiagram.mem_sup,rect_mem]
  omega

theorem hook_swap (a b : ℕ) : (hook a b).transpose=hook b a := by
  ext ⟨i,j⟩
  change (i,j)∈(hook a b).transpose ↔ (i,j)∈hook b a
  simp only [YoungDiagram.mem_transpose,Prod.swap_prod_mk,hook_mem]
  tauto

private theorem vertical (b : ℕ) : hook 0 b=rect (b+1) 1 := by
  ext ⟨i,j⟩
  change (i,j)∈hook 0 b ↔ (i,j)∈rect (b+1) 1
  simp only [hook_mem,rect_mem]
  omega

private theorem horizontal (a : ℕ) : hook a 0=rect 1 (a+1) := by
  rw [←hook_swap 0 a,vertical,rect_swap]

private theorem grow_a (a b : ℕ) :
    (hook (a+1) b).cells=insert (0,a+1) (hook a b).cells := by
  ext ⟨i,j⟩
  simp only [Finset.mem_insert,YoungDiagram.mem_cells,hook_mem,Prod.mk.injEq]
  omega

private theorem grow_b (a b : ℕ) :
    (hook a (b+1)).cells=insert (b+1,0) (hook a b).cells := by
  ext ⟨i,j⟩
  simp only [Finset.mem_insert,YoungDiagram.mem_cells,hook_mem,Prod.mk.injEq]
  omega

@[simp] theorem hook_card (a b : ℕ) : (hook a b).cells.card = a+b+1 := by
  induction a with
  | zero => simp [vertical]
  | succ a ih =>
    have hn : (0,a+1)∉(hook a b).cells := by simp [hook_mem]
    rw [grow_a,card_insert_of_notMem hn,ih]
    omega

private theorem chop_a (a b : ℕ) : hook a b ∈ down (hook (a+1) b) := by
  apply mem_down.mpr
  constructor
  · change (hook a b).cells⊆(hook (a+1) b).cells
    rw [grow_a];exact subset_insert ..
  · simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem chop_b (a b : ℕ) : hook a b ∈ down (hook a (b+1)) := by
  apply mem_down.mpr
  constructor
  · change (hook a b).cells⊆(hook a (b+1)).cells
    rw [grow_b];exact subset_insert ..
  · simp [Nat.add_assoc]

private theorem down_hooks (a b : ℕ) :
    down (hook (a+1) (b+1)) = {hook a (b+1),hook (a+1) b} := by
  ext μ
  simp only [mem_insert,mem_singleton]
  constructor
  · intro hd
    have h := mem_down.mp hd
    have ha : (hook (a+1) (b+1)).cells.card = μ.cells.card+1 := h.2
    have heq {ν : YoungDiagram} (le : μ≤ν) (ca : ν.cells.card+1=(hook (a+1) (b+1)).cells.card) :
        μ=ν := YoungDiagram.ext (Finset.eq_of_subset_of_card_le le (by omega))
    by_cases m : (0,a+1)∈μ
    · right
      have no : (b+1,0)∉μ := by
        intro mm
        have reverse : hook (a+1) (b+1) ≤ μ := by
          rintro ⟨i,j⟩ ht
          rcases hook_mem.mp ht with ⟨rfl,hh⟩|⟨rfl,hh⟩
          · exact μ.up_left_mem (le_refl 0) hh m
          · exact μ.up_left_mem hh (le_refl 0) mm
        have bad := Finset.card_le_card (show (hook (a+1) (b+1)).cells ⊆ μ.cells from reverse)
        omega
      apply heq _ (by simp;omega)
      intro x hx
      have e : x∈(hook (a+1) (b+1)).cells := h.1 hx
      rw [grow_b] at e
      exact (mem_insert.mp e).resolve_left (fun ee=>no (ee ▸ hx))
    · left
      apply heq _ (by simp;omega)
      intro x hx
      have e : x∈(hook (a+1) (b+1)).cells := h.1 hx
      rw [grow_a] at e
      exact (mem_insert.mp e).resolve_left (fun ee=>m (ee ▸ hx))
  · rintro (rfl|rfl)
    · exact chop_a a (b+1)
    · exact chop_b (a+1) b

theorem hook_step (a b k : ℕ) :
    walks down (k+1) (hook (a+1) (b+1)) =
      walks down k (hook a (b+1)) + walks down k (hook (a+1) b) := by
  have ne : hook a (b+1)≠hook (a+1) b := by
    intro e
    have hr : (0,a+1)∈hook (a+1) b := by simp [hook_mem]
    rw [←e] at hr
    simp [hook_mem] at hr
  simp [walks,down_hooks,ne]

theorem hook_initial {a b k : ℕ} (ha : k≤a) (hb : k≤b) :
    walks down k (hook a b)=2^k := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        rw [hook_step,ih (by omega) (by omega),ih (by omega) (by omega),pow_succ]
        omega

theorem hook_first_deficit (a b : ℕ) :
    walks down (min a b+1) (hook a b)<2^(min a b+1) := by
  suffices HH : ∀ k a b : ℕ, min a b=k → walks down (k+1) (hook a b)<2^(k+1) from HH _ a b rfl
  intro k
  induction k with
  | zero =>
    intro a b h
    rcases (show a=0 ∨ b=0 by omega) with rfl|rfl
    · simp [walks,vertical,down_rectangle (b+1) 1 (by omega) (by omega)]
    · simp [walks,horizontal,down_rectangle 1 (a+1) (by omega) (by omega)]
  | succ k ih =>
    intro a b h
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        rw [hook_step,pow_succ 2 (k+1)]
        by_cases eq : a=b
        · subst b
          have h1 := ih a (a+1) (by omega)
          have h2 := ih (a+1) a (by omega)
          omega
        · by_cases lt : a<b
          · have h1 := ih a (b+1) (by omega)
            have h2 := hook_initial (k:=k+1) (a:=a+1) (b:=b) (by omega) (by omega)
            omega
          · have h1 := hook_initial (k:=k+1) (a:=a) (b:=b+1) (by omega) (by omega)
            have h2 := ih (a+1) b (by omega)
            omega

theorem hook_reconstruct (a b c d : ℕ)
    (area : (hook a b).cells.card=(hook c d).cells.card)
    (prof : ∀ k, walks down k (hook a b)=walks down k (hook c d)) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have eq : min a b=min c d := by
    apply le_antisymm <;> by_contra! bad
    · have ha := hook_initial (k:=min c d+1) (a:=a) (b:=b) (by omega) (by omega)
      have hb := hook_first_deficit c d
      rw [←prof,ha] at hb;omega
    · have ha := hook_initial (k:=min a b+1) (a:=c) (b:=d) (by omega) (by omega)
      have hb := hook_first_deficit a b
      rw [prof,ha] at hb;omega
  simp only [hook_card] at area
  omega

theorem hook_horizontal_step (a k : ℕ) :
    walks down (k+1) (hook (a+1) 0)=walks down k (hook a 0) := by
  have sub := chop_a a 0
  rw [horizontal,down_rectangle 1 (a+1+1) (by omega) (by omega),mem_singleton] at sub
  rw [horizontal,walks,down_rectangle 1 (a+1+1) (by omega) (by omega),sum_singleton,sub]

theorem hook_vertical_step (b k : ℕ) :
    walks down (k+1) (hook 0 (b+1))=walks down k (hook 0 b) := by
  have sub := chop_b 0 b
  rw [vertical,down_rectangle (b+1+1) 1 (by omega) (by omega),mem_singleton] at sub
  rw [vertical,walks,down_rectangle (b+1+1) 1 (by omega) (by omega),sum_singleton,sub]

end
end Young444983
#print axioms Young444983.hook_reconstruct
