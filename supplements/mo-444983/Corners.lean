import Diagram
namespace Young444983
open Finset
open scoped Classical
noncomputable section

def drops (μ : YoungDiagram) : Finset ℕ :=
  (range μ.cells.card).filter fun i=>μ.rowLen (i+1)<μ.rowLen i

private theorem index_lt (μ : YoungDiagram) {i : ℕ} (pos : 0<μ.rowLen i) : i<μ.cells.card := by
  have mem : (i,0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr pos
  have hh := YoungDiagram.mem_iff_lt_colLen.mp mem
  exact hh.trans_le (by rw [μ.colLen_eq_card]; exact card_le_card (filter_subset _ _))

theorem drop_iff (μ : YoungDiagram) (i : ℕ) : i∈drops μ ↔ μ.rowLen (i+1)<μ.rowLen i := by
  simp only [drops,mem_filter,mem_range];exact ⟨And.right,fun h=>⟨index_lt μ (by omega),h⟩⟩

private def addRows (μ : YoungDiagram) := insert 0 ((drops μ).image Nat.succ)

private theorem addRow_zero (μ : YoungDiagram) : 0∈addRows μ := mem_insert_self ..
private theorem addRow_succ (μ : YoungDiagram) (i : ℕ) : i+1∈addRows μ ↔ μ.rowLen (i+1)<μ.rowLen i := by
  simp [addRows,drop_iff]

private def addCell (μ : YoungDiagram) (i : ℕ) : ℕ×ℕ := (i,μ.rowLen i)
def delCell (μ : YoungDiagram) (i : ℕ) : ℕ×ℕ := (i,μ.rowLen i-1)

private theorem add_fresh (μ : YoungDiagram) (i : ℕ) : addCell μ i ∉ μ.cells := by
  simp [addCell,YoungDiagram.mem_iff_lt_rowLen]

private theorem del_mem (μ : YoungDiagram) {i : ℕ} (hi : i ∈ drops μ) : delCell μ i ∈ μ.cells := by
  have := (drop_iff μ i).mp hi
  change (i,μ.rowLen i-1)∈μ; apply YoungDiagram.mem_iff_lt_rowLen.mpr;omega

private theorem valid_insert (μ : YoungDiagram) {i : ℕ} (hi : i ∈ addRows μ) :
    IsLowerSet (↑(insert (addCell μ i) μ.cells) : Set (ℕ×ℕ)) := by
  rintro ⟨l,k⟩ ⟨x,y⟩ hxy htop
  change (l,k) ∈ insert (addCell μ i) μ.cells at htop
  change (x,y) ∈ insert (addCell μ i) μ.cells
  have hx := hxy.1;have hy := hxy.2
  rcases mem_insert.mp htop with hh|old
  · have e1 : l=i := congrArg Prod.fst hh
    have e2 : k=μ.rowLen i := congrArg Prod.snd hh
    subst l;subst k
    by_cases xx : x=i
    · subst x
      by_cases yy : y=μ.rowLen i
      · exact mem_insert.mpr (Or.inl (by simp [addCell,yy]))
      · exact mem_insert.mpr (Or.inr (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)))
    · apply mem_insert.mpr;right;apply YoungDiagram.mem_iff_lt_rowLen.mpr
      cases i with
      | zero => omega
      | succ j => have dd := (addRow_succ μ j).mp hi; have := μ.rowLen_anti x j (by omega);omega
  · exact mem_insert.mpr (Or.inr (μ.isLowerSet hxy old))

private theorem valid_erase (μ : YoungDiagram) {i : ℕ} (hi : i ∈ drops μ) :
    IsLowerSet (↑(μ.cells.erase (delCell μ i)) : Set (ℕ×ℕ)) := by
  rintro ⟨l,k⟩ ⟨x,y⟩ hxy htop
  change (l,k) ∈ μ.cells.erase (delCell μ i) at htop
  change (x,y) ∈ μ.cells.erase (delCell μ i)
  obtain ⟨ne,old⟩ := mem_erase.mp htop
  apply mem_erase.mpr; refine ⟨?_,μ.isLowerSet hxy old⟩
  intro h;have e1 : x=i := congrArg Prod.fst h; have e2 : y=μ.rowLen i-1 := congrArg Prod.snd h
  subst x;subst y
  have hx := hxy.1;have hy := hxy.2
  have ko := YoungDiagram.mem_iff_lt_rowLen.mp old
  have cut := (drop_iff μ i).mp hi
  have li : l=i := by
    by_contra! hh;have := μ.rowLen_anti (i+1) l (by omega);omega
  subst l;apply ne;change (i,k)=(i, μ.rowLen i-1);congr 1;omega

private theorem cells_of_valid (s : Finset (ℕ×ℕ)) (h : IsLowerSet (s : Set (ℕ×ℕ))) :
    (ofCells s).cells=s := by simp [ofCells,h]

private def grow (μ : YoungDiagram) (i : ℕ) := ofCells (insert (addCell μ i) μ.cells)
def shrink (μ : YoungDiagram) (i : ℕ) := ofCells (μ.cells.erase (delCell μ i))

private theorem grow_cells (μ : YoungDiagram) {i : ℕ} (hi : i∈addRows μ) :
    (grow μ i).cells=insert (addCell μ i) μ.cells := cells_of_valid _ (valid_insert μ hi)
theorem shrink_cells (μ : YoungDiagram) {i : ℕ} (hi : i∈drops μ) :
    (shrink μ i).cells=μ.cells.erase (delCell μ i) := cells_of_valid _ (valid_erase μ hi)

private theorem grow_up (μ : YoungDiagram) {i : ℕ} (hi : i∈addRows μ) : grow μ i∈up μ := by
  apply mem_up.mpr;constructor
  · change μ.cells ⊆ (grow μ i).cells;rw [grow_cells μ hi];exact subset_insert ..
  · rw [grow_cells μ hi,card_insert_of_notMem (add_fresh μ i)]

theorem shrink_down (μ : YoungDiagram) {i : ℕ} (hi : i∈drops μ) : shrink μ i∈down μ := by
  apply mem_down.mpr;constructor
  · change (shrink μ i).cells ⊆ μ.cells;rw [shrink_cells μ hi];exact erase_subset ..
  · rw [shrink_cells μ hi,card_erase_add_one (del_mem μ hi)]

private theorem grow_inj (μ : YoungDiagram) {i j : ℕ} (hi : i∈addRows μ) (hj : j∈addRows μ)
    (eq : grow μ i=grow μ j) : i=j := by
  have hc := congrArg YoungDiagram.cells eq;rw [grow_cells μ hi,grow_cells μ hj] at hc
  have hin : addCell μ i ∈ insert (addCell μ j) μ.cells := hc ▸ mem_insert_self ..
  exact congrArg Prod.fst ((mem_insert.mp hin).resolve_right (add_fresh μ i))

theorem shrink_inj (μ : YoungDiagram) {i j : ℕ} (hi : i∈drops μ) (hj : j∈drops μ)
    (eq : shrink μ i=shrink μ j) : i=j := by
  have hc := congrArg YoungDiagram.cells eq;rw [shrink_cells μ hi,shrink_cells μ hj] at hc
  by_contra! h
  have ne : delCell μ i≠delCell μ j := fun hh=>h (congrArg Prod.fst hh)
  have m := mem_erase.mpr ⟨ne,del_mem μ hi⟩
  rw [←hc] at m;exact notMem_erase _ _ m

private theorem grow_surj (μ : YoungDiagram) {ν : YoungDiagram} (hν : ν∈up μ) :
    ∃ i∈addRows μ, grow μ i=ν := by
  have h := mem_up.mp hν
  obtain ⟨⟨i,j⟩,fresh,eq⟩ := exists_eq_insert_iff.mpr ⟨(show μ.cells⊆ν.cells from h.1), h.2.symm⟩
  have head : (i,j)∈ν.cells := eq ▸ mem_insert_self ..
  have original : ∀ {z : ℕ×ℕ}, z∈ν.cells → z≠(i,j) → z∈μ.cells := by
    intro z hz hn;rw [←eq] at hz;exact (mem_insert.mp hz).resolve_left hn
  have jmin : μ.rowLen i≤j := by by_contra! lt;exact fresh (YoungDiagram.mem_iff_lt_rowLen.mpr lt)
  have jexact : j=μ.rowLen i := by
    by_contra! ne
    have ht := ν.up_left_mem (le_refl i) jmin head
    have old := original ht (by intro zz;have ee:=congrArg Prod.snd zz;exact ne ee.symm)
    exact (Nat.lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp old)
  subst j
  have idx : i∈addRows μ := by
    cases i with
    | zero => exact addRow_zero μ
    | succ k =>
      apply (addRow_succ μ k).mpr
      have top := ν.up_left_mem (Nat.le_succ k) (le_refl _) head
      apply YoungDiagram.mem_iff_lt_rowLen.mp
      exact original top (by intro zz;have ee : k=k+1 := congrArg Prod.fst zz;omega)
  refine ⟨i,idx,YoungDiagram.ext ?_⟩
  rw [grow_cells μ idx];exact eq

theorem shrink_surj (μ : YoungDiagram) {ν : YoungDiagram} (hν : ν∈down μ) :
    ∃ i∈drops μ, shrink μ i=ν := by
  have h := mem_down.mp hν
  obtain ⟨⟨i,j⟩,fresh,eq⟩ := exists_eq_insert_iff.mpr ⟨(show ν.cells⊆μ.cells from h.1),h.2.symm⟩
  have head : (i,j) ∈ μ.cells := eq ▸ mem_insert_self ..
  have maximal {a b : ℕ} (ha : i≤a) (hb : j≤b) (ht : (a,b)∈μ.cells) : (a,b)=(i,j) := by
    by_contra ne;rw [←eq] at ht
    exact fresh (ν.up_left_mem ha hb ((mem_insert.mp ht).resolve_left ne))
  have exactLen : μ.rowLen i=j+1 := by
    have low := YoungDiagram.mem_iff_lt_rowLen.mp head
    by_contra! ne
    have ht : (i,j+1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have ee : j+1=j := congrArg Prod.snd (maximal (le_refl i) (Nat.le_succ j) ht);omega
  have idx : i∈drops μ := by
    apply (drop_iff μ i).mpr;rw [exactLen]
    by_contra! ne
    have ht : (i+1,j) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have ee : i+1=i := congrArg Prod.fst (maximal (Nat.le_succ i) (le_refl j) ht);omega
  refine ⟨i,idx,YoungDiagram.ext ?_⟩
  rw [shrink_cells μ idx,←eq,show delCell μ i=(i,j) by simp [delCell,exactLen],erase_insert fresh]

theorem down_erase_iff {μ ν : YoungDiagram} : ν∈down μ ↔ ∃ i, μ.rowLen (i+1)<μ.rowLen i ∧
    ν.cells=μ.cells.erase (i,μ.rowLen i-1) := by
  constructor
  · intro h; obtain ⟨i,hi,eq⟩:=shrink_surj μ h
    exact ⟨i,(drop_iff μ i).mp hi,eq ▸ shrink_cells μ hi⟩
  · rintro ⟨i,d,eq⟩;have idx := (drop_iff μ i).mpr d
    have ee : ν=shrink μ i := YoungDiagram.ext (eq.trans (shrink_cells μ idx).symm)
    exact ee ▸ shrink_down μ idx

theorem card_drops (μ : YoungDiagram) : (drops μ).card=(down μ).card :=
  card_bij (fun i _=>shrink μ i) (fun _ hi=>shrink_down μ hi)
    (fun _ hi _ hj eq=>shrink_inj μ hi hj eq)
    (fun _ h=>by obtain ⟨i,hi,e⟩ := shrink_surj μ h; exact ⟨i,hi,e⟩)

theorem down_card_le (μ : YoungDiagram) : (down μ).card≤μ.cells.card := by
  have dg : (drops μ).card=(down μ).card := card_bij (fun i _=>shrink μ i)
    (fun _ hi=>shrink_down μ hi) (fun _ hi _ hj eq=>shrink_inj μ hi hj eq)
    (fun _ h=>by obtain ⟨i,hi,e⟩ := shrink_surj μ h; exact ⟨i,hi,e⟩)
  rw [←dg]; exact (card_le_card (filter_subset _ _)).trans (by simp)

theorem up_card (μ : YoungDiagram) : (up μ).card = (down μ).card+1 := by
  have ug : (addRows μ).card=(up μ).card := card_bij (fun i _=>grow μ i)
    (fun _ hi=>grow_up μ hi) (fun _ hi _ hj eq=>grow_inj μ hi hj eq) (fun _ h=>by obtain ⟨i,hi,e⟩ := grow_surj μ h; exact ⟨i,hi,e⟩)
  have dg : (drops μ).card=(down μ).card := card_bij (fun i _=>shrink μ i)
    (fun _ hi=>shrink_down μ hi) (fun _ hi _ hj eq=>shrink_inj μ hi hj eq) (fun _ h=>by obtain ⟨i,hi,e⟩ := shrink_surj μ h; exact ⟨i,hi,e⟩)
  rw [←ug,←dg,addRows,card_insert_of_notMem (by simp),card_image_of_injective _ Nat.succ_injective]

theorem row_pos_iff {μ : YoungDiagram} {i : ℕ} : 0<μ.rowLen i ↔ i<μ.colLen 0 :=
  YoungDiagram.mem_iff_lt_rowLen.symm.trans YoungDiagram.mem_iff_lt_colLen

private theorem last_drop {μ : YoungDiagram} (h : 0<μ.colLen 0) : μ.colLen 0-1 ∈ drops μ := by
  apply (drop_iff μ _).mpr
  rw [Nat.sub_add_cancel (by omega : 1≤μ.colLen 0)]
  have pos := (row_pos_iff (μ:=μ) (i:=μ.colLen 0-1)).mpr (by omega)
  have zero : μ.rowLen (μ.colLen 0)=0 := by
    by_contra! ne;have := (row_pos_iff (μ:=μ)).mp (show 0<μ.rowLen (μ.colLen 0) by omega);omega
  omega

theorem down_nonempty {μ : YoungDiagram} (h : 0<μ.cells.card) : (down μ).Nonempty := by
  obtain ⟨⟨i,j⟩,mem⟩ := card_pos.mp h
  have h00 := μ.up_left_mem (Nat.zero_le i) (Nat.zero_le j) mem
  have hcol := YoungDiagram.mem_iff_lt_colLen.mp h00
  exact ⟨_,shrink_down μ (last_drop hcol)⟩

theorem rectangle_of_one_down {μ : YoungDiagram} (hone : (down μ).card=1) :
    ∀ i, 0<μ.rowLen i → μ.rowLen i=μ.rowLen 0 := by
  have dg : (drops μ).card=(down μ).card := card_bij (fun i _=>shrink μ i)
    (fun _ hi=>shrink_down μ hi) (fun _ hi _ hj eq=>shrink_inj μ hi hj eq)
    (fun _ h=>by obtain ⟨i,hi,e⟩ := shrink_surj μ h; exact ⟨i,hi,e⟩)
  have uni := card_le_one.mp (show (drops μ).card≤1 by omega)
  intro i;induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have hlt := row_pos_iff.mp hi
    have last := last_drop (μ:=μ) (show 0<μ.colLen 0 by omega)
    have le := μ.rowLen_anti i (i+1) (Nat.le_succ i)
    have eq : μ.rowLen (i+1)=μ.rowLen i := by
      by_contra! ne
      have hd := (drop_iff μ i).mpr (lt_of_le_of_ne le ne)
      have same := uni _ hd _ last;omega
    exact eq.trans (ih (by omega))

end
end Young444983
#print axioms Young444983.up_card
#print axioms Young444983.down_nonempty
#print axioms Young444983.rectangle_of_one_down
