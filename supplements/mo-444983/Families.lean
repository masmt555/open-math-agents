import Hook
import Scalar
open Finset YWalk YHeight YScalar
namespace Young444983
noncomputable section

private theorem rectangle_from_few {μ : YoungDiagram} (pos : 0<μ.cells.card)
    (few : removeWays μ 1≤1) : ∃ a b : ℕ, 0<a ∧ 0<b ∧ μ=rect a b := by
  have h : (down μ).card≤1 := by simpa [remove_eq,walks] using few
  have p := card_pos.mpr (down_nonempty pos)
  have eq := rect_of_flat_rows (rectangle_of_one_down (μ:=μ) (by omega))
  have area : μ.cells.card=μ.colLen 0*μ.rowLen 0 := by
    calc
      μ.cells.card=(rect (μ.colLen 0) (μ.rowLen 0)).cells.card :=
        congrArg (fun z : YoungDiagram=>z.cells.card) eq
      _ = _ := rect_card .. 
  refine ⟨_,_,?_,?_,eq⟩
  · by_contra! nz
    rw [show μ.colLen 0=0 by omega,zero_mul] at area
    omega
  · by_contra! nz
    rw [show μ.rowLen 0=0 by omega,mul_zero] at area
    omega

theorem separate_few (n : ℕ) (μ ν : YoungDiagram) (hμ : μ.cells.card=n) (hν : ν.cells.card=n)
    (μfew : removeWays μ 1≤1) (νfew : removeWays ν 1≤1)
    (digits : Nat.ofDigits (n.factorial+2) ((List.range (n+1)).map (removeWays μ)) =
      Nat.ofDigits (n.factorial+2) ((List.range (n+1)).map (removeWays ν))) :
    ν=μ ∨ ν=μ.transpose := by
  by_cases nzero : n=0
  · left
    apply YoungDiagram.ext
    rw [Finset.card_eq_zero.mp (hμ.trans nzero), Finset.card_eq_zero.mp (hν.trans nzero)]
  have eqcode : code (n.factorial+2) μ=code (n.factorial+2) ν := by
    simpa only [code,hμ,hν] using digits
  have prof := (code_injective_on_profiles (hν.trans hμ.symm) (by rw [hμ];omega)).mp eqcode
  obtain ⟨a,b,ha,hb,em⟩ := rectangle_from_few (μ:=μ) (by omega) μfew
  obtain ⟨c,d,hc,hd,en⟩ := rectangle_from_few (μ:=ν) (by omega) νfew
  rw [em,en] at prof ⊢
  rw [em,rect_card] at hμ
  rw [en,rect_card] at hν
  rcases rect_reconstruct ha hb hc hd (hμ.trans hν.symm) prof with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (rect_swap ..).symm

theorem hook_from_extensions (a b c d : ℕ)
    (he : ∀ k ≤ (hook a b).cells.card+1,
      OMA.S_mo_444983.ext (hook a b) k = OMA.S_mo_444983.ext (hook c d) k) :
    hook c d=hook a b ∨ hook c d=(hook a b).transpose := by
  have area := rank_from_prefix _ _ he
  have eq := (finite_test ..).mpr he
  rcases hook_reconstruct a b c d area.symm ((YInc.down_equiv up_card _ _).mp eq) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (hook_swap ..).symm
end
end Young444983
#print axioms Young444983.separate_few
#print axioms Young444983.hook_from_extensions
