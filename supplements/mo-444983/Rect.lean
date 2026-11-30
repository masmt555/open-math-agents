import Diagram
import Walk
open Finset YWalk
namespace Young444983
noncomputable section

/-- The a-row, b-column rectangle. -/
def rect (a b : ℕ) : YoungDiagram where
  cells := range a ×ˢ range b
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨u,v⟩ h hi
    have ⟨hu,hv⟩ := h
    change (_ ∈ range a ×ˢ range b) at hi ⊢
    simp only [mem_product,mem_range] at hi ⊢
    omega

@[simp] lemma rect_mem {a b : ℕ} {x : ℕ×ℕ} : x∈rect a b ↔ x.1<a ∧ x.2<b := by
  change _∈range a ×ˢ range b ↔ _
  simp

@[simp] lemma rect_card (a b : ℕ) : (rect a b).cells.card=a*b := by simp [rect]
@[simp] lemma rect_swap (a b : ℕ) : (rect a b).transpose = rect b a := by
  ext ⟨i,j⟩
  simp [and_comm]

private def rot (a b : ℕ) (x : ℕ×ℕ) : ℕ×ℕ := (a-1-x.1,b-1-x.2)

private lemma rot_mem {a b : ℕ} {x : ℕ×ℕ} (h : x∈rect a b) : rot a b x∈rect a b := by
  rw [rect_mem] at h ⊢
  dsimp [rot]
  omega

private lemma rot_rot {a b : ℕ} {x : ℕ×ℕ} (h : x∈rect a b) : rot a b (rot a b x)=x := by
  rw [rect_mem] at h
  apply Prod.ext <;> dsimp [rot] <;> omega

/-- Rotate the complement within the fixed rectangle through 180 degrees. -/
def rectComplement (a b : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := (rect a b).cells.filter fun x=>rot a b x∉μ
  isLowerSet := by
    intro x y hxy hx
    change x ∈ (rect a b).cells.filter _ at hx
    change y ∈ (rect a b).cells.filter _
    obtain ⟨hx,hm⟩:=mem_filter.mp hx
    exact mem_filter.mpr ⟨(rect a b).isLowerSet hxy hx,fun hy=>hm (μ.isLowerSet
      (show rot a b x ≤ rot a b y from ⟨Nat.sub_le_sub_left hxy.1 _,Nat.sub_le_sub_left hxy.2 _⟩) hy)⟩

lemma comp_mem {a b : ℕ} {μ : YoungDiagram} {x : ℕ×ℕ} :
    x ∈ rectComplement a b μ ↔ x∈rect a b ∧ rot a b x∉μ := Finset.mem_filter
lemma comp_le (a b : ℕ) (μ : YoungDiagram) : rectComplement a b μ ≤ rect a b :=
  fun _ h => (comp_mem.mp h).1
lemma comp_comp {a b : ℕ} {μ : YoungDiagram} (h : μ≤rect a b) :
    rectComplement a b (rectComplement a b μ)=μ := by
  ext x
  change (x∈rectComplement a b (rectComplement a b μ)) ↔ x∈μ
  by_cases hx : x∈rect a b
  · simp [comp_mem,hx,rot_mem hx,rot_rot hx]
  · simp [comp_mem,hx,show x∉μ from fun hh=>hx (h hh)]

lemma comp_card {a b : ℕ} {μ : YoungDiagram} (h : μ≤rect a b) :
    (rectComplement a b μ).cells.card + μ.cells.card = a*b := by
  have hh : (rectComplement a b μ).cells.card=((rect a b).cells \ μ.cells).card := by
    apply card_bij (fun x _=>rot a b x)
    · intro x hx
      obtain ⟨hr,hn⟩:=comp_mem.mp hx
      exact mem_sdiff.mpr ⟨rot_mem hr,hn⟩
    · intro x hx y hy e
      simpa [rot_rot (comp_mem.mp hx).1,rot_rot (comp_mem.mp hy).1] using congrArg (rot a b) e
    · intro x hx
      obtain ⟨hr,hn⟩:=mem_sdiff.mp hx
      exact ⟨rot a b x,comp_mem.mpr ⟨rot_mem hr,by rwa [rot_rot hr]⟩,rot_rot hr⟩
  rw [hh,card_sdiff_add_card_eq_card h,rect_card]

private lemma comp_anti (a b : ℕ) {μ ν : YoungDiagram} (h : μ≤ν) :
    rectComplement a b ν ≤ rectComplement a b μ :=
  fun _ hx=>comp_mem.mpr ⟨(comp_mem.mp hx).1,fun hh=>(comp_mem.mp hx).2 (h hh)⟩

private lemma comp_cover {a b : ℕ} {μ ν : YoungDiagram} (h : Cover μ ν) (hr : ν≤rect a b) :
    Cover (rectComplement a b ν) (rectComplement a b μ) := by
  refine ⟨comp_anti a b h.1,?_⟩
  have := comp_card hr
  have := comp_card (h.1.trans hr)
  have := h.2
  omega

@[simp] lemma comp_bot (a b : ℕ) : rectComplement a b ⊥ = rect a b := by
  ext x
  change _∈rectComplement a b ⊥ ↔ _
  simp [comp_mem]
@[simp] lemma comp_top (a b : ℕ) : rectComplement a b (rect a b) = ⊥ := by
  have h := comp_comp (a:=a) (b:=b) (μ:=⊥) bot_le
  simpa only [comp_bot] using h

private lemma down_bounded {a b k : ℕ} (w : Walk down (rect a b) k) (i : Fin (k+1)) :
    w.val i ≤ rect a b := by
  induction i using Fin.induction with
  | zero => rw [w.property.1]
  | succ i ih => exact (mem_down.mp (w.property.2 i)).1.trans ih

private lemma up_card_pos {k : ℕ} (w : Walk up ⊥ k) (i : Fin (k+1)) :
    (w.val i).cells.card=i.val := by
  induction i using Fin.induction with
  | zero => rw [w.property.1];rfl
  | succ i ih => rw [(mem_up.mp (w.property.2 i)).2,ih];rfl

private lemma small_fits {μ : YoungDiagram} {a b : ℕ}
    (ha : μ.cells.card ≤ a) (hb : μ.cells.card ≤ b) : μ ≤ rect a b := by
  rintro ⟨i,j⟩ hij
  have hi := YoungDiagram.mem_iff_lt_colLen.mp hij
  have hj := YoungDiagram.mem_iff_lt_rowLen.mp hij
  have hr : μ.rowLen i ≤ μ.cells.card := by rw [μ.rowLen_eq_card]; exact card_le_card (filter_subset _ _)
  have hc : μ.colLen j ≤ μ.cells.card := by rw [μ.colLen_eq_card]; exact card_le_card (filter_subset _ _)
  rw [rect_mem]
  exact ⟨hi.trans_le (hc.trans ha),hj.trans_le (hr.trans hb)⟩

def reflectWalk (a b k : ℕ) (w : Walk down (rect a b) k) : Walk up ⊥ k :=
  ⟨fun i=>rectComplement a b (w.val i),by exact (congrArg (rectComplement a b) w.property.1).trans (comp_top a b),
    fun i=>mem_up.mpr (comp_cover (mem_down.mp (w.property.2 i)) (down_bounded w i.castSucc))⟩

private theorem reflect_inj (a b k : ℕ) : Function.Injective (reflectWalk a b k) := by
  intro w v h
  apply Subtype.ext
  funext i
  have e := congrArg (fun z : Walk up ⊥ k=>rectComplement a b (z.val i)) h
  change rectComplement a b (rectComplement a b (w.val i))=
    rectComplement a b (rectComplement a b (v.val i)) at e
  simpa [comp_comp (down_bounded w i),comp_comp (down_bounded v i)] using e

theorem reflect_range {a b k : ℕ} (w : Walk up ⊥ k) :
    w ∈ Set.range (reflectWalk a b k) ↔ ∀ i, w.val i ≤ rect a b := by
  constructor
  · rintro ⟨v,rfl⟩ i
    exact comp_le _ _ _
  · intro h
    refine ⟨⟨fun i=>rectComplement a b (w.val i),by exact (congrArg (rectComplement a b) w.property.1).trans (comp_bot a b),
      fun i=>mem_down.mpr (comp_cover (mem_up.mp (w.property.2 i)) (h i.succ))⟩,?_⟩
    apply Subtype.ext
    funext i
    exact comp_comp (h i)

theorem rect_first_counts {a b k : ℕ} (ha : k ≤ a) (hb : k ≤ b) :
    walks down k (rect a b) = walks up k ⊥ := by
  rw [←count,←count]
  apply Nat.card_congr (Equiv.ofBijective (reflectWalk a b k) ⟨reflect_inj a b k,?_⟩)
  intro w
  apply (reflect_range w).mpr
  intro i
  apply small_fits <;> rw [up_card_pos w i] <;> have := i.isLt <;> omega

private def columnWalk (k : ℕ) : Walk up ⊥ k :=
  ⟨fun i=>rect i.val 1,by apply YoungDiagram.ext; simp [rect],by
    intro i
    apply mem_up.mpr
    refine ⟨?_,by simp⟩
    intro x hx
    exact rect_mem.mpr ⟨(rect_mem.mp hx).1.trans_le (Nat.le_succ _),(rect_mem.mp hx).2⟩⟩

private def rowWalk (k : ℕ) : Walk up ⊥ k :=
  ⟨fun i=>rect 1 i.val,by apply YoungDiagram.ext; simp [rect],by
    intro i
    apply mem_up.mpr
    refine ⟨?_,by simp⟩
    intro x hx
    exact rect_mem.mpr ⟨(rect_mem.mp hx).1,(rect_mem.mp hx).2.trans_le (Nat.le_succ _)⟩⟩

theorem rect_first_deficit (a b : ℕ) :
    walks down (min a b+1) (rect a b) < walks up (min a b+1) ⊥ := by
  let k := min a b+1
  have no : ¬ Function.Surjective (reflectWalk a b k) := by
    intro h
    by_cases hab : a ≤ b
    · have bound := (reflect_range (columnWalk k)).mp (h _) (Fin.last k)
      have memb : (a,0)∈rect k 1 := rect_mem.mpr ⟨by dsimp [k];omega,by simp⟩
      have hbad := rect_mem.mp (bound memb)
      simpa using hbad.1
    · have bound := (reflect_range (rowWalk k)).mp (h _) (Fin.last k)
      have memb : (0,b)∈rect 1 k := rect_mem.mpr ⟨by simp,by dsimp [k];omega⟩
      have hbad := rect_mem.mp (bound memb)
      simpa using hbad.2
  rw [←count,←count]
  let := finite_walk down k (rect a b)
  let := finite_walk up k ⊥
  let := Fintype.ofFinite (Walk down (rect a b) k)
  let := Fintype.ofFinite (Walk up ⊥ k)
  simpa [Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_injective_not_surjective _ (reflect_inj a b k) no

theorem rect_of_flat_rows {μ : YoungDiagram}
    (flat : ∀ i, 0<μ.rowLen i → μ.rowLen i=μ.rowLen 0) :
    μ = rect (μ.colLen 0) (μ.rowLen 0) := by
  ext ⟨i,j⟩
  change (i,j)∈μ ↔ (i,j)∈rect (μ.colLen 0) (μ.rowLen 0)
  rw [rect_mem,YoungDiagram.mem_iff_lt_rowLen]
  constructor
  · intro h
    have hr : 0<μ.rowLen i := by omega
    exact ⟨YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hr),flat i hr ▸ h⟩
  · rintro ⟨h₁,h₂⟩
    have hr : 0<μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h₁)
    rwa [flat i hr]

theorem rect_reconstruct {a b c d : ℕ} (hab : 0<a) (hba : 0<b) (hcd : 0<c) (hdc : 0<d)
    (area : a*b=c*d) (h : ∀ k, walks down k (rect a b)=walks down k (rect c d)) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have eq : min a b=min c d := by
    apply le_antisymm <;> by_contra! bad
    · have ha := rect_first_counts (k:=min c d+1) (a:=a) (b:=b) (by omega) (by omega)
      have hb := rect_first_deficit c d
      rw [← h,ha] at hb;omega
    · have ha := rect_first_counts (k:=min a b+1) (a:=c) (b:=d) (by omega) (by omega)
      have hb := rect_first_deficit a b
      rw [h,ha] at hb;omega
  rcases le_total a b with ab|ba <;> rcases le_total c d with cd|dc
  · rw [min_eq_left ab,min_eq_left cd] at eq
    subst c
    exact Or.inl ⟨rfl,Nat.eq_of_mul_eq_mul_left hab area⟩
  · rw [min_eq_left ab,min_eq_right dc] at eq
    subst d
    exact Or.inr ⟨rfl,Nat.eq_of_mul_eq_mul_left hab (area.trans (Nat.mul_comm _ _))⟩
  · rw [min_eq_right ba,min_eq_left cd] at eq
    subst c
    exact Or.inr ⟨Nat.eq_of_mul_eq_mul_left hba ((Nat.mul_comm _ _).trans area),rfl⟩
  · rw [min_eq_right ba,min_eq_right dc] at eq
    subst d
    exact Or.inl ⟨Nat.eq_of_mul_eq_mul_right hba area,rfl⟩

end
end Young444983
#print axioms Young444983.rect_reconstruct
