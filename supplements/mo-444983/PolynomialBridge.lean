import Incidence
import Corners

namespace Young444983
open YAlg Finset
noncomputable section

/-- Coefficients of the mixed raising/lowering operator in powers of the lowering operator. -/
def weight : ℕ → ℕ → ℕ → ℕ
  | 0, j, a => if j=a then 1 else 0
  | i+1, 0, a => weight i 1 a + weight i 0 a
  | i+1, j+1, a => weight i (j+2) a + weight i (j+1) a + (j+1)*weight i j a

lemma weight_above (i j a : ℕ) (h : i+j<a) : weight i j a=0 := by
  induction i generalizing j with
  | zero => simp [weight,show j≠a by omega]
  | succ i ih => cases j with
    | zero => simp [weight,ih 1 (by omega),ih 0 (by omega)]
    | succ j => simp [weight,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]

lemma weight_top (i j : ℕ) : weight i j (i+j)=1 := by
  induction i generalizing j with
  | zero => simp [weight]
  | succ i ih => cases j with
    | zero =>
      rw [weight,show i+1+0=i+1 by omega,ih 1,weight_above _ _ _ (by omega)]
    | succ j =>
      rw [weight,show i+1+(j+1)=i+(j+2) by omega,ih (j+2),weight_above i (j+1) _ (by omega),weight_above i j _ (by omega)];simp

lemma mixed_weights {α : Type*} (U D : Op α) (h0 : U 1=D 1+1)
    (hc : ∀ f, U (D f)=D (U f)+f) (i j t : ℕ) (large : i+j<t) (x : α) :
    mixed U D i j x=∑ a ∈ range t, weight i j a * iter D a 1 x := by
  induction i generalizing j t with
  | zero =>
    change iter D j 1 x=_
    simp [weight,ite_mul,show j<t by omega]
  | succ i ih => cases j with
    | zero =>
      have e := congrFun (first U D h0 i) x
      rw [Pi.add_apply,ih 1 t (by omega),ih 0 t (by omega)] at e
      simpa only [weight,add_mul,sum_add_distrib] using e
    | succ j =>
      have e := congrFun (next U D h0 hc i j) x
      rw [Pi.add_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ih (j+2) t (by omega),ih (j+1) t (by omega),ih j t (by omega),mul_sum] at e
      simpa only [weight,add_mul,sum_add_distrib,mul_assoc] using e

theorem extension_polynomial : ∃ A : ℕ → ℕ → ℕ, ∀ μ k,
    OMA.S_mo_444983.ext μ k = YWalk.walks down k μ + ∑ j ∈ range k, A k j*YWalk.walks down j μ := by
  refine ⟨fun k j=>weight k 0 j,fun μ k=>?_⟩
  have base : op up 1 = op down 1 + 1 := by ext z;simpa [op] using up_card z
  have e:=mixed_weights (op up) (op down) base (YInc.difference up_card) k 0 (k+1) (by omega) μ
  change iter (op up) k 1 μ=_ at e
  rw [sum_range_succ,show weight k 0 k=1 by simpa using weight_top k 0,one_mul] at e
  rw [YWalk.source_count up (fun _ _=>mem_up)]
  simpa only [YInc.iter_walk,add_comm] using e

end
end Young444983
#print axioms Young444983.extension_polynomial
