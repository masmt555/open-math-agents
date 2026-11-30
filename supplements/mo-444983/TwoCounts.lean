import Staircase
import PolynomialBridge
namespace Young444983
open YAlg Finset OMA.S_mo_444983
open scoped Classical
noncomputable section

theorem ext_one (μ : YoungDiagram) : ext μ 1=(down μ).card+1 := by
  rw [YWalk.source_count up (fun _ _=>mem_up)]
  simpa [YWalk.walks] using up_card μ

theorem ext_two (μ : YoungDiagram) : ext μ 2=YWalk.walks down 2 μ+2*(down μ).card+2 := by
  have base : op up 1=op down 1+1 := by ext z;simpa [op] using up_card z
  have he:=mixed_weights (op up) (op down) base (YInc.difference up_card) 2 0 3 (by decide) μ
  change iter (op up) 2 1 μ=_ at he
  simp only [YInc.iter_walk,sum_range_succ,sum_range_zero,weight] at he
  have h0 : YWalk.walks down 0 μ=1 := rfl
  have h1 : YWalk.walks down 1 μ=(down μ).card := by simp [YWalk.walks]
  rw [YWalk.source_count up (fun _ _=>mem_up)];rw [h0,h1] at he;norm_num at he;omega

theorem bounds_two (μ : YoungDiagram) :
    ext μ 1*(ext μ 1-1)+2≤ext μ 2 ∧ ext μ 2≤ext μ 1*(ext μ 1+1) := by
  have e:=second_profile μ
  have hu:=card_filter_le (s:=drops μ) (p:=horizontalUnit μ)
  have hv:=card_filter_le (s:=drops μ) (p:=verticalUnit μ)
  rw [card_drops] at hu hv
  rw [ext_one,ext_two];simp only [Nat.add_sub_cancel];constructor <;> nlinarith

theorem lower_bound_identifies {μ ν : YoungDiagram}
    (eq : ext μ 2=ext μ 1*(ext μ 1-1)+2)
    (e1 : ext μ 1=ext ν 1) (e2 : ext μ 2=ext ν 2) : μ=ν := by
  simp only [ext_one,ext_two,Nat.add_sub_cancel] at eq e1 e2
  have cc : (down μ).card=(down ν).card := by omega
  apply staircase_identified (μ:=μ) (ν:=ν) _ cc (by omega)
  nlinarith

end
end Young444983
#print axioms Young444983.bounds_two
#print axioms Young444983.lower_bound_identifies
