import TwoResult
import TerminalShape
open Young444983 YWalk YHeight Finset OMA.S_mo_444983
namespace YTwo
open scoped Classical
noncomputable section

lemma area_transpose (μ : YoungDiagram) : μ.transpose.cells.card=μ.cells.card := by
  simp [YoungDiagram.transpose,Equiv.finsetCongr_apply]

lemma walks_transpose (k : ℕ) (μ : YoungDiagram) : walks down k μ.transpose=walks down k μ := by
  induction k generalizing μ with
  | zero => rfl
  | succ k ih =>
    change (∑ x∈down μ.transpose,walks down k x)=∑ x∈down μ,walks down k x
    symm
    apply sum_bij (fun x _ => x.transpose)
    · intro x hx
      obtain ⟨le,eq⟩:=mem_down.mp hx
      exact mem_down.mpr ⟨YoungDiagram.transpose_mono le,by simpa only [area_transpose] using eq⟩
    · intro x _ y _ e;exact YoungDiagram.transpose_eq_iff.mp e
    · intro y hy
      refine ⟨y.transpose,?_,YoungDiagram.transpose_transpose y⟩
      obtain ⟨le,eq⟩:=mem_down.mp hy
      exact mem_down.mpr ⟨(show y.transpose≤μ by simpa only [YoungDiagram.transpose_transpose] using YoungDiagram.transpose_mono le),by simpa only [area_transpose] using eq⟩
    · intro x _;exact (ih x).symm

lemma shape_of_no_third {μ : YoungDiagram} (h : (2,0)∉μ) : ∃ b d, μ=shape b d := by
  let b:=μ.rowLen 1
  let a:=μ.rowLen 0
  have hab : b≤a := μ.rowLen_anti 0 1 (by decide)
  refine ⟨b,a-b,?_⟩
  ext ⟨i,j⟩
  change (i,j)∈μ ↔ (i,j)∈shape b (a-b)
  rw [mem_shape,show b+(a-b)=a by omega]
  constructor
  · intro hm
    rcases i with _|i
    · exact Or.inl ⟨rfl,YoungDiagram.mem_iff_lt_rowLen.mp hm⟩
    · rcases i with _|i
      · exact Or.inr ⟨rfl,YoungDiagram.mem_iff_lt_rowLen.mp hm⟩
      · exact (h (μ.up_left_mem (by omega) (by omega) hm)).elim
  · rintro (⟨rfl,hj⟩|⟨rfl,hj⟩) <;> exact YoungDiagram.mem_iff_lt_rowLen.mpr hj

lemma hook22_iff {μ : YoungDiagram} : hook 2 2≤μ ↔ (2,0)∈μ ∧ (0,2)∈μ := by
  constructor
  · intro h;exact ⟨h (hook_mem.mpr (by omega)),h (hook_mem.mpr (by omega))⟩
  · rintro ⟨h1,h2⟩ ⟨i,j⟩ hm
    rcases hook_mem.mp hm with ⟨rfl,hj⟩|⟨rfl,hi⟩
    · exact μ.up_left_mem (le_refl _) hj h2
    · exact μ.up_left_mem hi (le_refl _) h1

lemma thin_iff {μ : YoungDiagram} : ¬ hook 2 2≤μ ↔ (∃ b d, μ=shape b d) ∨ (∃ b d, μ.transpose=shape b d) := by
  constructor
  · intro h;rw [hook22_iff] at h
    by_cases hr : (2,0)∈μ
    · right;apply shape_of_no_third
      simpa only [YoungDiagram.mem_transpose,Prod.swap_prod_mk] using (fun hc => h ⟨hr,hc⟩ : (0,2)∉μ)
    · exact Or.inl (shape_of_no_third hr)
  · rintro (⟨b,d,e⟩|⟨b,d,e⟩) h
    · have m:=(hook22_iff.mp h).1;rw [e,mem_shape] at m;omega
    · have m : (2,0)∈μ.transpose := YoungDiagram.mem_transpose.mpr (hook22_iff.mp h).2
      rw [e,mem_shape] at m;omega

private lemma small_two (b d : ℕ) (sz : 2*b+d=5) :
    walks down 2 (shape b d)+1=2*walks down 1 (shape b d) := by
  have hb : b≤2 := by omega
  have hd : d≤5 := by omega
  interval_cases b <;> interval_cases d <;> first | omega |
    norm_num [two_step,show ∀ x,walks down 0 x=1 from fun _=>rfl]

theorem five_base (μ : YoungDiagram) (sz : μ.cells.card=(hook 2 2).cells.card) :
    walks down 2 μ+1=2*walks down 1 μ+(if μ=hook 2 2 then 1 else 0) := by
  by_cases h : hook 2 2≤μ
  · have e : μ=hook 2 2 := (YoungDiagram.ext (eq_of_subset_of_card_le h sz.le)).symm
    subst μ
    norm_num [hook_step,show ∀ x,walks down 0 x=1 from fun _=>rfl]
  · rw [if_neg (fun e=>h (le_of_eq e.symm)),Nat.add_zero]
    simp only [hook_card] at sz
    rcases thin_iff.mp h with ⟨b,d,rfl⟩|⟨b,d,e⟩
    · exact small_two _ _ (by simpa [shape_size] using sz)
    · have hn := congrArg (fun z : YoungDiagram => z.cells.card) e
      simp only [area_transpose,shape_size] at hn
      rw [←walks_transpose 2 μ,←walks_transpose 1 μ,e]
      exact small_two _ _ (by omega)
theorem arbitrary_two_reconstruct (b d : ℕ) (ν : YoungDiagram)
    (he : ∀ k ≤ (shape b d).cells.card+1, ext (shape b d) k=ext ν k) :
    ν=shape b d ∨ ν=(shape b d).transpose := by
  have rank:=rank_from_prefix _ _ he
  have all:=(finite_test _ _).mpr he
  have same:=(YInc.down_equiv up_card _ _).mp all
  have absent : ¬ hook 2 2 ≤ shape b d := thin_iff.mpr (Or.inl ⟨b,d,rfl⟩)
  have absentν : ¬ hook 2 2≤ν := fun h=>absent
    ((endpoint_le_iff_of_profiles _ five_base _ _ rank.symm same).mpr h)
  rcases thin_iff.mp absentν with ⟨B,D,eq⟩|⟨B,D,eq⟩
  · subst ν
    exact two_reconstruct (by simpa only [shape_size] using rank.symm) (fun k _=>all k)
  · have hr : 2*b+d=2*B+D := by
      have h:=congrArg (fun z : YoungDiagram=>z.cells.card) eq
      simp only [area_transpose,shape_size] at h rank
      omega
    have e : ∀ k, ext (shape b d) k=ext (shape B D) k :=
      (YInc.down_equiv up_card _ _).mpr (by
        intro k;rw [same,←eq,walks_transpose])
    rcases two_reconstruct hr (fun k _=>e k) with a|a
    · exact Or.inr (YoungDiagram.transpose_eq_iff_eq_transpose.mp (eq.trans a))
    · exact Or.inl (YoungDiagram.transpose_eq_iff.mp (eq.trans a))

end
end YTwo
#print axioms YTwo.arbitrary_two_reconstruct
#print axioms YTwo.five_base
