import OMAReductions.R_oeis_a203484_R1

/-!
# The 2-adic denominator of the cubic generalized factorial

This proves hypothesis H1 of the reduction in PR #87019 for the sequence of Vladimir Shevelev and Peter J. C. Moses.
The leading coefficient forces the predicted denominator. Newton's identity
and integer power sums provide a common denominator with the same 2-part.

Credit: @masmt555.
-/

section

open Polynomial
open OMA.S_oeis_a203484
open scoped fwdDiff

namespace OMA.QDenom

private theorem top_diff_value (p : Polynomial ℚ) :
    (fwdDiff (1:ℚ))^[p.natDegree] p.eval 0 = p.leadingCoeff * p.natDegree.factorial := by
  rw [p.fwdDiff_iter_degree_eq_factorial]
  rfl

private theorem derivative_degree_leading (f g : Polynomial ℚ) (hg : g ≠ 0)
    (he : fwdDiff (1:ℚ) f.eval = g.eval) :
    f.natDegree = g.natDegree+1 ∧
    f.leadingCoeff * (g.natDegree+1 : ℕ) = g.leadingCoeff := by
  have fg (k : ℕ) : (fwdDiff (1:ℚ))^[k+1] f.eval = (fwdDiff (1:ℚ))^[k] g.eval := by
    rw [Function.iterate_succ_apply, he]
  have hf : f ≠ 0 := by
    rintro rfl
    apply hg
    apply Polynomial.funext
    intro x
    simpa [fwdDiff] using (congrFun he x).symm
  have top (p : Polynomial ℚ) (hp : p ≠ 0) :
      (fwdDiff (1:ℚ))^[p.natDegree] p.eval 0 ≠ 0 := by
    rw [top_diff_value]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp) (by positivity)
  have d : f.natDegree = g.natDegree+1 := by
    apply le_antisymm
    · by_contra! h
      obtain ⟨k,hk⟩ : ∃ k, f.natDegree = k+1 := ⟨f.natDegree-1, by omega⟩
      have e := fg k
      rw [← hk, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P:=g) (by omega)] at e
      exact (top f hf) (congrFun e 0)
    · by_contra! h
      have e := fg g.natDegree
      rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P:=f) h] at e
      exact (top g hg) (congrFun e.symm 0)
  refine ⟨d, ?_⟩
  have e := fg g.natDegree
  rw [← d] at e
  have h := congrFun e 0
  rw [top_diff_value, top_diff_value, d, Nat.factorial_succ, Nat.cast_mul] at h
  apply mul_right_cancel₀ (by positivity : (g.natDegree.factorial : ℚ) ≠ 0)
  linear_combination h

private theorem q_difference (Q : ℕ → Polynomial ℚ) (h : IsQ 3 Q) (n : ℕ) :
    fwdDiff (1:ℚ) (Q (n+1)).eval = (taylor 1 (X^3 * Q n)).eval := by
  have poly : taylor 1 (Q (n+1)) - Q (n+1) = taylor 1 (X^3 * Q n) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℚ))).mono
    rintro x ⟨k,rfl⟩
    change (taylor 1 (Q (n+1)) - Q (n+1)).eval (k:ℚ) = (taylor 1 (X^3 * Q n)).eval (k:ℚ)
    simp only [eval_sub, taylor_eval, eval_mul, eval_pow, eval_X]
    rw [← Nat.cast_add_one, h.2 n (k+1), h.2 n k, Finset.sum_Icc_succ_top (by omega)]
    push_cast
    ring
  funext x
  simpa [fwdDiff, taylor_eval] using congrArg (fun f : Polynomial ℚ => f.eval x) poly

theorem q_degree_and_lead (Q : ℕ → Polynomial ℚ) (h : IsQ 3 Q) (n : ℕ) :
    (Q n).natDegree = 4*n ∧ (Q n).leadingCoeff = (4^n * (n.factorial : ℚ))⁻¹ := by
  induction n with
  | zero => simp [h.1]
  | succ n ih =>
    have hq : Q n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (by rw [ih.2]; positivity)
    have hn : (taylor 1 (X^3 * Q n)).natDegree = 3+4*n := by
      rw [natDegree_taylor, natDegree_mul (pow_ne_zero 3 X_ne_zero) hq, natDegree_X_pow, ih.1]
    have hl : (taylor 1 (X^3 * Q n)).leadingCoeff = (4^n * (n.factorial : ℚ))⁻¹ := by
      rw [leadingCoeff_taylor, leadingCoeff_mul, leadingCoeff_X_pow, one_mul, ih.2]
    have ht : taylor 1 (X^3 * Q n) ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (by rw [hl]; positivity)
    obtain ⟨d,c⟩ := derivative_degree_leading _ _ ht (q_difference Q h n)
    rw [hn] at d c
    rw [hl] at c
    refine ⟨by omega, ?_⟩
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    push_cast at c ⊢
    field_simp at c ⊢
    linear_combination c

theorem leading_coefficient (Q : ℕ → Polynomial ℚ) (h : IsQ 3 Q) (n : ℕ) :
    (Q n).leadingCoeff = (4^n * (n.factorial : ℚ))⁻¹ := (q_degree_and_lead Q h n).2

end OMA.QDenom

end

section

namespace OMA.CubicFactorial
open Polynomial Finset

/-- Only an odd multiplier is necessary to clear denominators bounded by 2^e. -/
private theorem odd_clears {d : ℕ} (e : ℕ) (hd : 0 < d) (hb : d ≤ 2^e) :
    ∃ g : ℕ, Odd g ∧ d ∣ g*2^e := by
  induction e generalizing d with
  | zero =>
    have h : d=1 := by simp at hb; omega
    exact ⟨1,odd_one,by simp [h]⟩
  | succ e ih =>
    by_cases he : Even d
    · obtain ⟨v,rfl⟩ := he
      rw [pow_succ] at hb
      obtain ⟨g,hg,t,ht⟩ := ih (d:=v) (by omega) (by omega)
      refine ⟨g,hg,t,?_⟩
      rw [pow_succ,← mul_assoc,ht]
      ring
    · exact ⟨d,Nat.not_even_iff_odd.mp he,dvd_mul_right _ _⟩

private theorem fall_difference (s : ℕ) (x : ℤ) :
    (descPochhammer ℤ (s+1)).eval (x+1) - (descPochhammer ℤ (s+1)).eval x =
      ((s:ℤ)+1)*(descPochhammer ℤ s).eval x := by
  conv_lhs => lhs; rw [descPochhammer_succ_left]
  rw [eval_mul,eval_X,eval_comp,eval_sub,eval_X,eval_one,add_sub_cancel_right,
    descPochhammer_succ_eval]
  ring

private theorem fall_partial_sum (s : ℕ) :
    ∃ B : Polynomial ℤ, ∀ x : ℕ, B.eval (x:ℤ) =
       ((s:ℤ)+1)*∑ i ∈ Icc 1 x, (descPochhammer ℤ s).eval (i:ℤ) := by
  let F := descPochhammer ℤ (s+1)
  refine ⟨F.comp (X+1) - C (F.eval 1),?_⟩
  intro x
  simp only [eval_sub,eval_comp,eval_add,eval_X,eval_one,eval_C]
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Finset.sum_Icc_succ_top (by omega),mul_add,← ih]
    have hd := fall_difference s (x+1:ℤ)
    change (descPochhammer ℤ (s+1)).eval _ - _ = _
    push_cast
    dsimp [F] at *
    linarith

private theorem mixed_partial_sum (j r s : ℕ) (bound : r+s+1 ≤ 4^j) :
    ∃ g : ℕ, Odd g ∧ ∃ Z : Polynomial ℤ, ∀ x : ℕ,
      Z.eval (x:ℤ) = (g:ℤ)*4^j * ∑ i ∈ Icc 1 x,
        (i:ℤ)^r * (descPochhammer ℤ s).eval (i:ℤ) := by
  induction r generalizing s with
  | zero =>
    have hp : (4:ℕ)^j = 2^(2*j) := by rw [pow_mul]; norm_num
    obtain ⟨g,hg,t,ht⟩ := odd_clears (2*j) (d:=s+1) (by omega) (by rw [← hp]; omega)
    rw [←hp] at ht
    obtain ⟨B,hB⟩ := fall_partial_sum s
    refine ⟨g,hg,C (t:ℤ)*B,?_⟩
    intro x
    simp only [eval_mul,eval_C,hB,pow_zero,one_mul]
    have h := congrArg (fun v : ℕ => (v:ℤ)) ht
    push_cast at h
    rw [h]
    ring
  | succ r ih =>
    obtain ⟨g,hg,Z,hZ⟩ := ih (s+1) (by omega)
    obtain ⟨h,hh,U,hU⟩ := ih s (by omega)
    refine ⟨g*h,hg.mul hh, C (h:ℤ)*Z + C ((s:ℤ)*g)*U,?_⟩
    intro x
    have decomposition :
        (∑ i ∈ Icc 1 x, (i:ℤ)^(r+1) * (descPochhammer ℤ s).eval (i:ℤ)) =
        (∑ i ∈ Icc 1 x, (i:ℤ)^r * (descPochhammer ℤ (s+1)).eval (i:ℤ)) +
          (s:ℤ) * ∑ i ∈ Icc 1 x, (i:ℤ)^r * (descPochhammer ℤ s).eval (i:ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [descPochhammer_succ_eval,pow_succ]
      ring
    simp only [eval_add,eval_mul,eval_C,hZ,hU,decomposition,Nat.cast_mul]
    ring

/-- Cubic power sums admit a common odd multiple clearing all coefficients
after multiplying by 4^j. -/
theorem power_sum_poly (j : ℕ) (_hj : 0 < j) :
    ∃ S : Polynomial ℚ, (∀ x : ℕ, S.eval (x:ℚ) = ∑ t ∈ Icc 1 x, (t:ℚ)^(3*j)) ∧
      ∃ g : ℕ, Odd g ∧ ∃ Z : Polynomial ℤ,
        C ((g:ℚ)*4^j)*S = Z.map (Int.castRingHom ℚ) := by
  have hb (m : ℕ) : 3*m+1 ≤ 4^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ]; omega
  obtain ⟨g,hg,Z,hZ⟩ := mixed_partial_sum j (3*j) 0 (by simpa using hb j)
  let v : ℚ := (g:ℚ)*4^j
  let S := C v⁻¹ * Z.map (Int.castRingHom ℚ)
  have hg0 : g ≠ 0 := by obtain ⟨k,h⟩ := hg; omega
  have hv : v ≠ 0 := mul_ne_zero (by exact_mod_cast hg0) (by positivity)
  refine ⟨S,?_,g,hg,Z,?_⟩
  · intro x
    have he := hZ x
    simp only [descPochhammer_zero,eval_one,mul_one] at he
    have hcast := congrArg (fun z : ℤ => (z:ℚ)) he
    push_cast at hcast
    have heval : (Z.map (Int.castRingHom ℚ)).eval (x:ℚ) = (Int.castRingHom ℚ) (Z.eval (x:ℤ)) := by
      simpa using Polynomial.eval_map_apply (p:=Z) (Int.castRingHom ℚ) (x:ℤ)
    simp only [S, eval_mul,eval_C,heval,Int.coe_castRingHom,hcast]
    change v⁻¹ * (v * _) = _
    rw [←mul_assoc,inv_mul_cancel₀ hv,one_mul]
  · change C v * (C v⁻¹ * _) = _
    rw [←mul_assoc, ←map_mul, mul_inv_cancel₀ hv,map_one,one_mul]

end OMA.CubicFactorial

end

section

open Finset Polynomial OMA.S_oeis_a203484

namespace OMA.CubicFactorial

private theorem sum_Icc_succ (f : ℕ → ℚ) (x : ℕ) :
    ∑ i ∈ Icc 1 (x + 1), f i = ∑ i ∈ Icc 1 x, f i + f (x+1) := by
  rw [Finset.sum_Icc_succ_top (by omega)]

private theorem q_step {Q : ℕ → Polynomial ℚ} (hQ : IsQ 3 Q) (n x : ℕ) :
    (Q (n+1)).eval ((x+1 : ℕ):ℚ) = (Q (n+1)).eval (x : ℚ) +
      ((x+1 : ℕ) : ℚ)^3 * (Q n).eval ((x+1 : ℕ):ℚ) := by
  rw [hQ.2 n (x+1), hQ.2 n x, sum_Icc_succ]

private theorem geometric_step {Q : ℕ → Polynomial ℚ} (hQ : IsQ 3 Q) (n x : ℕ) :
    (Q n).eval ((x+1 : ℕ):ℚ) =
    ∑ j ∈ range (n+1), (Q (n-j)).eval (x : ℚ) * (((x+1 : ℕ) : ℚ)^3)^j := by
  induction n with
  | zero => simp [hQ.1]
  | succ n ih =>
    rw [q_step hQ n x, ih, Finset.sum_range_succ' _ (n+1)]
    simp only [pow_zero, mul_one, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [Finset.mul_sum]
    conv_rhs => rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro k _
    rw [pow_succ]
    ring

/-- Newton's identity at natural arguments for the complete homogeneous polynomial
in the cubes of 1 through x. -/
theorem newton_sum {Q : ℕ → Polynomial ℚ} (hQ : IsQ 3 Q) (n x : ℕ) :
    ((n+1 : ℕ) : ℚ) * (Q (n+1)).eval (x : ℚ) =
    ∑ j ∈ range (n+1), (Q (n-j)).eval (x : ℚ) *
      ∑ t ∈ Icc 1 x, (t : ℚ)^(3*(j+1)) := by
  induction n generalizing x with
  | zero =>
    simp [hQ.2 0 x, hQ.1]
  | succ n hn =>
    induction x with
    | zero =>
      have hz := hQ.2 (n+1) 0
      simp at hz
      simp [hz]
    | succ x hx =>
      let y : ℚ := ((x+1 : ℕ) : ℚ)^3
      let h (m t : ℕ) := (Q m).eval (t : ℚ)
      let s (m t : ℕ) := ∑ i ∈ Icc 1 t, (i : ℚ)^(3*m)
      have hp (j : ℕ) : s (j+1) (x+1) = s (j+1) x + y^(j+1) := by
        dsimp [s, y]
        rw [sum_Icc_succ, ← pow_mul]
      have hgeo : h (n+1) (x+1) = ∑ j ∈ range (n+2), h (n+1-j) x * y^j :=
        geometric_step hQ (n+1) x
      have hinc (m : ℕ) : h (m+1) (x+1) = h (m+1) x + y * h m (x+1) :=
        q_step hQ m x
      have hh := hn (x+1)
      change ((n+1:ℕ):ℚ) * h (n+1) (x+1) =
        ∑ j ∈ range (n+1), h (n-j) (x+1) * s (j+1) (x+1) at hh
      change ((n+2:ℕ):ℚ) * h (n+2) x =
        ∑ j ∈ range (n+2), h (n+1-j) x * s (j+1) x at hx
      change ((n+2:ℕ):ℚ) * h (n+2) (x+1) =
        ∑ j ∈ range (n+2), h (n+1-j) (x+1) * s (j+1) (x+1)
      have hsum : (∑ j ∈ range (n+2), h (n+1-j) (x+1) * s (j+1) (x+1)) =
          (∑ j ∈ range (n+2), h (n+1-j) x * s (j+1) (x+1)) +
          y * ∑ j ∈ range (n+1), h (n-j) (x+1) * s (j+1) (x+1) := by
        rw [Finset.sum_range_succ (n := n+1), Finset.sum_range_succ (n := n+1)
          (f := fun j => h (n+1-j) x * s (j+1) (x+1))]
        simp only [Nat.sub_self]
        have h0 : h 0 (x+1) = h 0 x := by simp [h, hQ.1]
        rw [h0]
        suffices hw : (∑ j ∈ range (n+1), h (n+1-j) (x+1) * s (j+1) (x+1)) =
          (∑ j ∈ range (n+1), h (n+1-j) x * s (j+1) (x+1)) +
          ∑ j ∈ range (n+1), y * (h (n-j) (x+1) * s (j+1) (x+1)) by
          rw [hw, ← Finset.mul_sum]; ring
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        have hs : n+1-j = (n-j)+1 := by omega
        rw [hs, hinc]
        ring
      have hpow : (∑ j ∈ range (n+2), h (n+1-j) x * s (j+1) (x+1)) =
          (∑ j ∈ range (n+2), h (n+1-j) x * s (j+1) x) +
          y * (∑ j ∈ range (n+2), h (n+1-j) x * y^j) := by
        rw [Finset.mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        rw [hp, pow_succ]
        ring
      rw [hsum, hpow, ← hx, ← hh, ← hgeo, hinc]
      push_cast
      ring

end OMA.CubicFactorial

end

section

open Polynomial

namespace OMA.QDenom

theorem exists_oddIntegralPolys :
    ∃ G : Subsemiring (Polynomial ℚ), ∀ P : Polynomial ℚ, P ∈ G ↔
      ∃ g : ℕ, Odd g ∧ ∃ Z : Polynomial ℤ,
        C (g:ℚ) * P = Z.map (Int.castRingHom ℚ) := by
  have map_const_nat (k : ℕ) : (C (k:ℤ)).map (Int.castRingHom ℚ) = C (k:ℚ) := by
    rw [map_C, map_natCast]
  let G : Subsemiring (Polynomial ℚ) := {
    carrier := {P | ∃ g : ℕ, Odd g ∧ ∃ Z : Polynomial ℤ, C (g:ℚ) * P = Z.map (Int.castRingHom ℚ)}
    zero_mem' := ⟨1, odd_one, 0, by simp⟩
    one_mem' := ⟨1, odd_one, 1, by simp⟩
    add_mem' := by
      rintro P Q ⟨g,hg,Z,hZ⟩ ⟨h,hh,W,hW⟩
      refine ⟨g*h,hg.mul hh, C (h:ℤ)*Z+C (g:ℤ)*W, ?_⟩
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_const_nat, map_const_nat, ← hZ, ← hW, Nat.cast_mul, C_mul]
      ring
    mul_mem' := by
      rintro P Q ⟨g,hg,Z,hZ⟩ ⟨h,hh,W,hW⟩
      refine ⟨g*h,hg.mul hh,Z*W,?_⟩
      simp only [Polynomial.map_mul, ← hZ, ← hW, Nat.cast_mul, C_mul]
      ring }
  exact ⟨G,fun _ => Iff.rfl⟩

theorem odd_subsemiring_nat (G : Subsemiring (Polynomial ℚ)) (k : ℕ) :
    C (k : ℚ) ∈ G := by simp

end OMA.QDenom

end

section

open Finset Polynomial OMA.S_oeis_a203484

namespace OMA.CubicFactorial

/-- The scaled polynomial has only odd coefficient denominators. -/
theorem clear_upper {Q : ℕ → Polynomial ℚ} (hQ : IsQ 3 Q)
    (G : Subsemiring (Polynomial ℚ))
    (hG : ∀ P, P ∈ G ↔ ∃ g : ℕ, Odd g ∧ ∃ Z : Polynomial ℤ,
      Polynomial.C (g : ℚ) * P = Z.map (Int.castRingHom ℚ))
    (n : ℕ) :
    Polynomial.C (4^(n) * (n.factorial : ℚ)) * Q n ∈ G := by
  classical
  choose S hs hclear using fun j : ℕ ↦ power_sum_poly (j+1) (by omega)
  have hnat (k : ℕ) : Polynomial.C (k : ℚ) ∈ G := by
    simpa using G.natCast_mem k
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simpa [hQ.1] using G.one_mem
    | succ n =>
      have hpoly : Polynomial.C ((n+1 : ℕ) : ℚ) * Q (n+1) =
          ∑ j ∈ range (n+1), Q (n-j) * S j := by
        apply Polynomial.eq_of_infinite_eval_eq
        apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
        rintro _ ⟨x, rfl⟩
        simp only [Set.mem_ofPred_eq, eval_mul, eval_C, eval_finsetSum]
        simpa only [hs] using newton_sum hQ n x
      have hp : Polynomial.C (4^(n+1) * ((n+1).factorial : ℚ)) * Q (n+1) =
          ∑ j ∈ range (n+1), Polynomial.C (4^(n+1)*(n.factorial : ℚ)) * (Q (n-j) * S j) := by
        rw [← Finset.mul_sum, ← hpoly, ← mul_assoc, ← Polynomial.C_mul]
        congr 2
        rw [Nat.factorial_succ]
        push_cast
        ring
      rw [hp]
      apply G.sum_mem
      intro j hj
      have hj' := mem_range.mp hj
      obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial (Nat.sub_le n j)
      have hsG : Polynomial.C ((4 : ℚ)^(j+1)) * S j ∈ G := by
        apply (hG _).2
        obtain ⟨g, hg, Z, hz⟩ := hclear j
        exact ⟨g, hg, Z, by rwa [← mul_assoc, ← Polynomial.C_mul]⟩
      have hqG := ih (n-j) (by omega)
      have hterm := G.mul_mem (hnat k) (G.mul_mem hqG hsG)
      convert hterm using 1
      have hexp : n+1 = n-j + (j+1) := by omega
      rw [show (4:ℚ)^(n+1) = 4^(n-j) * 4^(j+1) by rw [← pow_add, ← hexp], hk]
      push_cast
      simp only [Polynomial.C_mul]
      ring

end OMA.CubicFactorial

end

section

namespace OMA.CubicFactorial
open Polynomial Finset

/-- A reciprocally monic polynomial whose prescribed common denominator has
only an odd extra factor has the same binary denominator as its leading term. -/
theorem polynomial_binary_denominator (p : Polynomial ℚ) (D : ℕ) (hD : 0 < D)
    (hlead : p.leadingCoeff = (D : ℚ)⁻¹)
    (hint : ∃ g : ℕ, Odd g ∧ ∃ Z : Polynomial ℤ,
      C ((g:ℚ)*D) * p = Z.map (Int.castRingHom ℚ)) :
    padicValNat 2 ((range (p.natDegree+1)).lcm fun j => (p.coeff j).den) = padicValNat 2 D := by
  obtain ⟨g,hg,Z,hZ⟩ := hint
  let L := (range (p.natDegree+1)).lcm fun j => (p.coeff j).den
  have hn : g ≠ 0 := by obtain ⟨m, hm⟩ := hg; omega
  have hM : 0 < g*D := Nat.mul_pos (Nat.pos_of_ne_zero hn) hD
  have lower : D ∣ L := by
    have h : (p.coeff p.natDegree).den ∣ L := Finset.dvd_lcm (by simp)
    change p.leadingCoeff.den ∣ L at h
    rwa [hlead, Rat.inv_natCast_den_of_pos hD] at h
  have upper : L ∣ g*D := by
    apply Finset.lcm_dvd
    intro j _
    have h := congrArg (fun P : Polynomial ℚ => P.coeff j) hZ
    simp only [coeff_C_mul,coeff_map,Int.coe_castRingHom] at h
    have e : p.coeff j = (Z.coeff j : ℚ) * ((g*D : ℕ):ℚ)⁻¹ := by
      apply (eq_mul_inv_iff_mul_eq₀ (by exact_mod_cast hM.ne')).mpr
      rw [Nat.cast_mul,mul_comm]
      exact h
    rw [e]
    have := Rat.mul_den_dvd (Z.coeff j : ℚ) (((g*D : ℕ):ℚ)⁻¹)
    simpa only [Rat.den_intCast,Rat.inv_natCast_den_of_pos hM,one_mul] using this
  have hL : L ≠ 0 := by rintro he; rw [he,zero_dvd_iff] at upper; omega
  have mono {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) : padicValNat 2 a ≤ padicValNat 2 b :=
    (padicValNat_dvd_iff_le hb).mp (pow_padicValNat_dvd.trans hab)
  have lo := mono hL lower
  have hi := mono hM.ne' upper
  rw [padicValNat.mul hn hD.ne', padicValNat.eq_zero_of_not_dvd hg.not_two_dvd_nat, zero_add] at hi
  exact le_antisymm hi lo

theorem gfact_binary_denominator (Q : ℕ → Polynomial ℚ) (n D : ℕ) (hD : 0 < D)
    (hlead : (Q n).leadingCoeff = (D : ℚ)⁻¹)
    (hint : ∃ g : ℕ, Odd g ∧ ∃ Z : Polynomial ℤ,
      C ((g:ℚ)*D) * Q n = Z.map (Int.castRingHom ℚ)) :
    padicValNat 2 (OMA.S_oeis_a203484.gfact Q n) = padicValNat 2 D :=
  polynomial_binary_denominator (Q n) D hD hlead hint

end OMA.CubicFactorial

end

section

/-- The exact exponent of 2 in the cubic generalized factorial, for every index. -/
theorem OMA.solution : OMA.R_oeis_a203484_R1.H1 := by
  intro Q hQ n
  let D := 4 ^ n * n.factorial
  apply OMA.CubicFactorial.gfact_binary_denominator Q n D (by dsimp [D]; positivity)
  · simpa [D] using OMA.QDenom.leading_coefficient Q hQ n
  · obtain ⟨G, hG⟩ := OMA.QDenom.exists_oddIntegralPolys
    obtain ⟨g, hg, Z, hZ⟩ := (hG _).mp (OMA.CubicFactorial.clear_upper hQ G hG n)
    refine ⟨g, hg, Z, ?_⟩
    simpa only [D, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Polynomial.C_mul, mul_assoc] using hZ

end
