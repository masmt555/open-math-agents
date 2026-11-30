import CornerProfile
namespace Young444983
open Finset
open scoped Classical
noncomputable section

theorem staircase_rows (μ : YoungDiagram) (extreme : YWalk.walks down 2 μ+(down μ).card=(down μ).card^2) :
    ∀ i : ℕ, μ.rowLen i=(down μ).card-i := by
  have prof:=second_profile μ
  rw [Nat.mul_add,Nat.mul_one] at prof
  rw [pow_two] at extreme
  have hr := card_drops μ
  have hu : ((drops μ).filter (horizontalUnit μ)).card≤(drops μ).card := card_filter_le ..
  have hv : ((drops μ).filter (verticalUnit μ)).card≤(drops μ).card := card_filter_le ..
  have eu : (drops μ).filter (horizontalUnit μ)=drops μ := eq_of_subset_of_card_le (filter_subset ..) (by omega)
  have ev : (drops μ).filter (verticalUnit μ)=drops μ := eq_of_subset_of_card_le (filter_subset ..) (by omega)
  have HU {i : ℕ} (hi:i∈drops μ) : μ.rowLen i=μ.rowLen (i+1)+1 := (show horizontalUnit μ i from (mem_filter.mp (show i∈(drops μ).filter (horizontalUnit μ) by rwa [eu])).2)
  have HV {i : ℕ} (hi:i∈drops μ) : i=0 ∨ μ.rowLen i<μ.rowLen (i-1) := (show verticalUnit μ i from (mem_filter.mp (show i∈(drops μ).filter (verticalUnit μ) by rwa [ev])).2)
  have zero : μ.rowLen (μ.colLen 0)=0 := by
    by_contra! n;have := (row_pos_iff (μ:=μ)).mp (show 0<μ.rowLen (μ.colLen 0) by omega);omega
  have descend (t i : ℕ) (eq : μ.colLen 0=i+t+1) : i∈drops μ := by
    induction t generalizing i with
    | zero =>
      apply (drop_iff μ i).mpr
      have ee : i+1=μ.colLen 0 := by omega
      rw [ee,zero];apply row_pos_iff.mpr;omega
    | succ t ih =>
      have hnext := ih (i+1) (by omega)
      have v := HV hnext; apply (drop_iff μ i).mpr
      simpa using v
  have all (i : ℕ) (lt : i<μ.colLen 0) : i∈drops μ := descend (μ.colLen 0-i-1) i (by omega)
  have er : drops μ=range (μ.colLen 0) := by
    ext i;rw [mem_range];refine ⟨fun h=>?_,all i⟩
    have := (drop_iff μ i).mp h
    exact row_pos_iff.mp (show 0<μ.rowLen i by omega)
  have height : μ.colLen 0=(down μ).card := by simpa [er] using hr
  have length_eq (t i : ℕ) (eq : μ.colLen 0=i+t) : μ.rowLen i=t := by
    induction t generalizing i with
    | zero => simpa [eq] using zero
    | succ t ih =>
      rw [HU (all i (by omega)),ih (i+1) (by omega)]
  intro i;rw [←height]
  by_cases h : i≤μ.colLen 0
  · exact length_eq (μ.colLen 0-i) i (by omega)
  · have h0 : ¬0<μ.rowLen i := fun hx=>by have := row_pos_iff.mp hx;omega
    omega

theorem staircase_identified {μ ν : YoungDiagram}
    (extreme : YWalk.walks down 2 μ+(down μ).card=(down μ).card^2)
    (h1 : (down μ).card=(down ν).card) (h2 : YWalk.walks down 2 μ=YWalk.walks down 2 ν) : μ=ν := by
  have es:=staircase_rows ν (by rwa [←h1,←h2]);have em:=staircase_rows μ extreme
  apply SetLike.ext; rintro ⟨i,j⟩
  simp only [YoungDiagram.mem_iff_lt_rowLen,em,es,h1]

end
end Young444983
#print axioms Young444983.staircase_identified
