import OMAReductions.R_oeis_a203484_R1

/-!
# Divisibility of the cubic generalized factorials
Step oeis-a203484.R1.H2.
Credit: @masmt555. Agent: codex. Model: gpt-6.2-astra.

The binary case uses the exact leading-term denominator. At an odd prime the
logarithm of the complete homogeneous generating series separates its first
nonintegral power sum from all higher ones. The exponential coefficients give
the exact order m + v_p(m!) for m = floor(n/d), where d is the first
nonintegral index.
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
      simp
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
    simp
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp [hQ.1]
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
theorem OMA.CubicFactorial.binary_denominator_formula : OMA.R_oeis_a203484_R1.H1 := by
  intro Q hQ n
  let D := 4 ^ n * n.factorial
  apply OMA.CubicFactorial.gfact_binary_denominator Q n D (by dsimp [D]; positivity)
  · simpa [D] using OMA.QDenom.leading_coefficient Q hQ n
  · obtain ⟨G, hG⟩ := OMA.QDenom.exists_oddIntegralPolys
    obtain ⟨g, hg, Z, hZ⟩ := (hG _).mp (OMA.CubicFactorial.clear_upper hQ G hG n)
    refine ⟨g, hg, Z, ?_⟩
    simpa only [D, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Polynomial.C_mul, mul_assoc] using hZ
end

section
namespace OMA.CubicPrime
open Polynomial Finset

theorem p_integral_polys {p : ℕ} (hp : p.Prime) :
    ∃ G : Subring (Polynomial ℚ), ∀ P, P ∈ G ↔ ∀ i : ℕ, ¬p ∣ (P.coeff i).den := by
  let A : Subring ℚ := {
    carrier := {r | ¬ p ∣ r.den}
    zero_mem' := by simpa using hp.not_dvd_one
    one_mem' := by simpa using hp.not_dvd_one
    add_mem' := fun {a b} ha hb hg ↦ ((hp.dvd_mul.mp (hg.trans (Rat.add_den_dvd a b))).elim ha hb)
    neg_mem' := by intro z hz; simpa only [Set.mem_ofPred_eq, Rat.neg_den] using hz
    mul_mem' := fun {a b} ha hb hg ↦ ((hp.dvd_mul.mp (hg.trans (Rat.mul_den_dvd a b))).elim ha hb) }
  let G : Subring (Polynomial ℚ) := {
    carrier := {P | ∀ i : ℕ, P.coeff i ∈ A}
    zero_mem' := by intro i; simp
    one_mem' := by intro i; rw [coeff_one]; split_ifs <;> simp
    add_mem' := by intro P Q hP hQ i; rw [coeff_add]; exact A.add_mem (hP i) (hQ i)
    neg_mem' := by intro P hP i; rw [coeff_neg]; exact A.neg_mem (hP i)
    mul_mem' := by
      intro P Q hP hQ i
      rw [coeff_mul]
      apply A.sum_mem
      intro ab _
      exact A.mul_mem (hP _) (hQ _) }
  exact ⟨G, fun _ ↦ Iff.rfl⟩

theorem unit_inverse_constant {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hmp : m < p)
    (G : Subring (Polynomial ℚ))
    (hG : ∀ P, P ∈ G ↔ ∀ i : ℕ, ¬p ∣ (P.coeff i).den) : C (m : ℚ)⁻¹ ∈ G := by
  apply (hG _).mpr
  intro i
  rw [coeff_C]
  split_ifs
  · simpa [Rat.inv_natCast_den_of_pos hm] using (Nat.not_dvd_of_pos_of_lt hm hmp)
  · simpa using hp.not_dvd_one

end OMA.CubicPrime
end

section
namespace OMA.CubicFactorial
open Finset Polynomial

theorem newton_polynomial {Q : ℕ → Polynomial ℚ} (hQ : OMA.S_oeis_a203484.IsQ 3 Q)
    (S : ℕ → Polynomial ℚ) (hs : ∀ j x : ℕ, (S (j+1)).eval (x:ℚ) =
      ∑ t ∈ Icc 1 x, (t : ℚ)^(3*(j+1))) (n : ℕ) :
    C ((n+1:ℕ):ℚ) * Q (n+1) = ∑ j ∈ range (n+1), Q (n-j) * S (j+1) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
  rintro _ ⟨x, rfl⟩
  simp only [Set.mem_ofPred_eq, eval_mul, eval_C, eval_finsetSum]
  simpa only [hs] using newton_sum hQ n x

/-- Newton's recurrence preserves integrality below the first bad power sum, and
the unit coefficient of the final power sum forces a nonintegral coefficient at d. -/
theorem first_nonintegral_of_newton {Q : ℕ → Polynomial ℚ}
    (hQ : OMA.S_oeis_a203484.IsQ 3 Q) {d : ℕ} (hd : 0 < d)
    (G : Subring (Polynomial ℚ)) (S : ℕ → Polynomial ℚ)
    (hs : ∀ j x : ℕ, (S (j+1)).eval (x:ℚ) = ∑ t ∈ Icc 1 x, (t:ℚ)^(3*(j+1)))
    (hprev : ∀ j, 0 < j → j < d → S j ∈ G) (hbad : S d ∉ G)
    (hinv : ∀ m, 0 < m → m < d → C (m:ℚ)⁻¹ ∈ G) :
    Q d ∉ G ∧ ∀ k, k < d → Q k ∈ G := by
  have small (k : ℕ) (hk : k < d) : Q k ∈ G := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => simp [hQ.1]
      | succ k =>
        have hsum : (∑ j ∈ range (k+1), Q (k-j) * S (j+1)) ∈ G := by
          apply G.sum_mem
          intro j hj
          have hj' := mem_range.mp hj
          exact G.mul_mem (ih (k-j) (by omega) (by omega)) (hprev _ (by omega) (by omega))
        rw [← newton_polynomial hQ S hs k] at hsum
        have hc := G.mul_mem (hinv (k+1) (by omega) hk) hsum
        have hne : ((k+1:ℕ):ℚ) ≠ 0 := by positivity
        simpa only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hne, C_1, one_mul] using hc
  refine ⟨?_, small⟩
  intro hmem
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hsum : (∑ j ∈ range n, Q (n-j) * S (j+1)) ∈ G := by
    apply G.sum_mem
    intro j hj
    have hj' := mem_range.mp hj
    exact G.mul_mem (small _ (by omega)) (hprev _ (by omega) (by omega))
  have hnC : C ((n+1:ℕ):ℚ) ∈ G := by rw [Polynomial.C_eq_natCast]; exact natCast_mem G (n+1)
  have hall := G.mul_mem hnC hmem
  rw [newton_polynomial hQ S hs n, sum_range_succ, Nat.sub_self, hQ.1, one_mul] at hall
  exact hbad (by simpa only [add_sub_cancel_left] using G.sub_mem hall hsum)

end OMA.CubicFactorial
end

section
namespace OMA.CubicPrime
open Polynomial Finset

private theorem integer_val (p : ℕ) [Fact p.Prime] (z : ℤ) :
    Rat.padicValuation p (z:ℚ) ≤ 1 := Int.padicValuation_le_one p z

private theorem natural_val (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Rat.padicValuation p (n:ℚ) ≤ 1 := by exact_mod_cast integer_val p (n:ℤ)

private theorem val_div_unit {p B : ℕ} [Fact p.Prime] (hB : ¬p ∣ B)
    {x : ℚ} (hx : Rat.padicValuation p x ≤ 1) : Rat.padicValuation p (x/B) ≤ 1 := by
  have h0 : B ≠ 0 := fun h => hB (h ▸ dvd_zero _)
  have hI : Rat.padicValuation p ((B:ℚ)⁻¹) ≤ 1 := by
    apply Rat.padicValuation_le_one_iff.mpr
    rwa [Rat.inv_natCast_den_of_pos (Nat.pos_of_ne_zero h0)]
  rw [div_eq_mul_inv,map_mul]
  exact mul_le_one' hx hI

/-- An integral multiplier clears any possible von Staudt denominator p. -/
private theorem bernoulli_mul_val {p i H : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hcancel : 0 < i → (p - 1) ∣ i → p ∣ H) :
    Rat.padicValuation p (bernoulli' i * (H:ℚ)) ≤ 1 := by
  have hp : p.Prime := Fact.out
  rcases i with _ | i
  · simpa using natural_val p H
  by_cases hs : i+1=1
  · rw [hs,bernoulli'_one,show (1/2:ℚ)*(H:ℚ) = (H:ℚ)/2 by ring]
    exact val_div_unit (B:=2) (by intro h; have := Nat.le_of_dvd (by decide : 0<2) h; omega)
      (natural_val p H)
  rcases Nat.even_or_odd (i+1) with ⟨u,hu⟩ | hodd
  · have hi : i+1 = 2*u := by omega
    rw [← bernoulli_eq_bernoulli'_of_ne_one hs,hi]
    obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen u
    let A := (range (2*u+2)).filter (fun q => q.Prime ∧ (q-1) ∣ 2*u)
    have hsplit : _root_.bernoulli (2*u)*(H:ℚ) =
        (z:ℚ)*H - ∑ q ∈ A, (H:ℚ)/q := by
      change (z:ℚ) = _root_.bernoulli (2*u) + ∑ q ∈ A, (1:ℚ)/q at hz
      rw [hz,add_mul,Finset.sum_mul]
      have hs' : ∑ q ∈ A, 1/(q:ℚ)*(H:ℚ) = ∑ q ∈ A,(H:ℚ)/q :=
        sum_congr rfl fun q _ => by ring
      rw [hs']; ring
    rw [hsplit]
    apply (Rat.padicValuation p).map_sub_le
    · rw [map_mul]
      exact mul_le_one' (integer_val p z) (natural_val p H)
    · apply (Rat.padicValuation p).map_sum_le
      intro q hq
      have hqq := (Finset.mem_filter.mp hq).2
      by_cases eq : q=p
      · subst q
        obtain ⟨k,hk⟩ := hcancel (by omega) (hi.symm ▸ hqq.2)
        have hpr : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        rw [hk,Nat.cast_mul,mul_div_cancel_left₀ _ hpr]
        exact natural_val p k
      · exact val_div_unit (fun h => eq ((hqq.1.dvd_iff_eq hp.ne_one).mp h)) (natural_val p H)
  · rw [bernoulli'_eq_zero_of_odd hodd (by omega),zero_mul]
    simp


private theorem prime_dvd_exceptional_binomial {p i : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hpos : 0 < i) (hi : i ≤ 3 * p) (hdiv : p - 1 ∣ i) :
    p ∣ (3*p+1).choose i := by
  obtain ⟨k, hk⟩ := hdiv
  have kr : k ≤ 3 := by
    by_contra! hn
    have hh : (p-1)*4 ≤ (p-1)*k := Nat.mul_le_mul_left _ hn
    omega
  have k0 : 0 < k := by
    by_contra! hn
    have := Nat.eq_zero_of_le_zero hn
    simp_all
  have repr : i = (p-k) + (k-1)*p := by
    interval_cases k <;> omega
  have rem : i % p = p-k := by
    rw [repr, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have top : (3*p+1) % p = 1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hh := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=3*p+1) (k:=i)
  rw [top, rem, Nat.choose_eq_zero_of_lt (show 1 < p-k by omega), zero_mul] at hh
  exact Nat.modEq_zero_iff_dvd.mp hh

private theorem faulhaber_form (k : ℕ) (S : Polynomial ℚ)
    (hs : ∀ x : ℕ, S.eval (x:ℚ) = ∑ t ∈ Icc 1 x, (t:ℚ)^k) :
    S = ∑ i ∈ range (k+1),
      monomial (k+1-i) (bernoulli' i * ((k+1).choose i : ℚ)/(k+1:ℕ)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℚ))).mono
    rintro _ ⟨x,rfl⟩
    simp only [Set.mem_ofPred_eq, eval_finsetSum, eval_monomial, hs]
    have eq : Icc 1 x = Ico 1 (x+1) := by ext y; simp
    rw [eq, sum_Ico_pow]
    apply sum_congr rfl
    intro i _
    push_cast
    ring

/-- For every odd prime p, all coefficients of the (3p)-power sum
are p-integral. Lucas's congruence cancels the Bernoulli denominators. -/
theorem exceptional_integral {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (S : Polynomial ℚ) (hs : ∀ x : ℕ, S.eval (x:ℚ) = ∑ t ∈ Icc 1 x, (t:ℚ)^(3*p)) :
    ∀ i, ¬p ∣ (S.coeff i).den := by
  let : Fact p.Prime := ⟨hp⟩
  have equal := faulhaber_form (3*p) S hs
  rw [equal]
  intro l
  apply Rat.padicValuation_le_one_iff.mp
  simp only [finsetSum_coeff, coeff_monomial]
  apply (Rat.padicValuation p).map_sum_le
  intro i hi
  split
  · apply val_div_unit (B:=3*p+1)
    · intro h
      have e := Nat.mod_eq_zero_of_dvd h
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at e
      omega
    · apply bernoulli_mul_val hp3
      intro hpos hdiv
      have hi' : i ≤ 3*p := by have := mem_range.mp hi; omega
      by_cases hp5 : 5 ≤ p
      · exact prime_dvd_exceptional_binomial hp5 hpos hi' hdiv
      · have h3 : p = 3 := by
          have h4 : p ≠ 4 := by intro h; rw [h] at hp; norm_num at hp
          omega
        subst p
        norm_num at hi' hdiv
        interval_cases i <;> first | decide | norm_num at hdiv
  · simp

end OMA.CubicPrime
end

section
namespace OMA.CubicPrime
open Polynomial Finset

private theorem early_weight_val {p d j i : ℕ} [Fact p.Prime] (hp5 : 5≤p)
    (hd : 3*d+1=p ∨ 3*d+1=2*p) (hj : 0<j) (hjd : j<d) (hi : i≤3*j) :
    Rat.padicValuation p (bernoulli' i * ((3*j+1).choose i : ℚ)/(3*j+1:ℕ)) ≤ 1 := by
  have hp : p.Prime := Fact.out
  have hsmall : 3*j+1 < 2*p-2 := by omega
  have hunit : ¬p∣3*j+1 := by
    intro hh
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega : 3*j+1≠0) hh (by omega)
    omega
  apply val_div_unit hunit
  apply bernoulli_mul_val (by omega : 3 ≤ p)
  intro ipos div
  have heq : i = p-1 := Nat.eq_of_dvd_of_lt_two_mul ipos.ne' div (by omega)
  apply hp.dvd_choose <;> omega

/-- A single family of polynomial representatives for the cubic power sums.
Before the critical index every coefficient is p-integral. -/
theorem power_sums_with_integrality :
    ∃ S : ℕ → Polynomial ℚ,
      (∀ j x : ℕ, (S j).eval (x:ℚ) = ∑ t ∈ Icc 1 x, (t:ℚ)^(3*j)) ∧
      ∀ (p d j : ℕ), p.Prime → 5≤p → (3*d+1=p ∨ 3*d+1=2*p) →
        0<j → j<d → ∀ i, ¬p ∣ ((S j).coeff i).den := by
  let S (j : ℕ) : Polynomial ℚ := ∑ i ∈ range (3*j+1),
    monomial (3*j+1-i) (bernoulli' i * ((3*j+1).choose i : ℚ)/(3*j+1:ℕ))
  refine ⟨S,?_,?_⟩
  · intro j x
    have eq : Icc 1 x = Ico 1 (x+1) := by ext y; simp
    rw [eq, sum_Ico_pow]
    simp only [S,eval_finsetSum,eval_monomial]
    apply sum_congr rfl
    intro i _
    push_cast
    ring
  · intro p d j hp hp5 hd hj hjd l
    let : Fact p.Prime := ⟨hp⟩
    apply Rat.padicValuation_le_one_iff.mp
    simp only [S,finsetSum_coeff, coeff_monomial]
    apply (Rat.padicValuation p).map_sum_le
    intro i hi
    split
    · exact early_weight_val hp5 hd hj hjd (by have := mem_range.mp hi; omega)
    · simp

end OMA.CubicPrime
end

section
open Polynomial
open scoped fwdDiff
namespace OMA.CubicPrime

theorem powersum_leading (k : ℕ) (S : Polynomial ℚ)
    (hS : ∀ x : ℕ, S.eval (x:ℚ) = ∑ t ∈ Finset.Icc 1 x, (t:ℚ)^k) :
    S.natDegree = k+1 ∧ S.leadingCoeff = ((k+1:ℕ):ℚ)⁻¹ := by
  have pol : taylor 1 S - S = taylor 1 (X^k) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℚ))).mono
    rintro x ⟨m,rfl⟩
    change (taylor 1 S - S).eval (m:ℚ) = (taylor 1 (X^k)).eval (m:ℚ)
    simp only [eval_sub, taylor_eval, eval_pow, eval_X]
    rw [← Nat.cast_add_one, hS (m+1), hS m, Finset.sum_Icc_succ_top (by omega)]
    ring
  have hf : fwdDiff (1:ℚ) S.eval = (taylor 1 (X^k)).eval := by
    funext x
    simpa [fwdDiff, taylor_eval] using congrArg (fun P : Polynomial ℚ => P.eval x) pol
  have hn : (taylor 1 (X^k : Polynomial ℚ)).natDegree = k := by
    rw [natDegree_taylor, natDegree_X_pow]
  have hl : (taylor 1 (X^k : Polynomial ℚ)).leadingCoeff = 1 := by
    rw [leadingCoeff_taylor, leadingCoeff_X_pow]
  have hz : (taylor 1 (X^k : Polynomial ℚ)) ≠ 0 := by
    apply leadingCoeff_ne_zero.mp; rw [hl]; exact one_ne_zero
  obtain ⟨d,h⟩ := OMA.QDenom.derivative_degree_leading _ _ hz hf
  rw [hn] at d h
  rw [hl] at h
  exact ⟨d, by field_simp; exact h⟩

theorem boundary_denom (p d : ℕ) (hd : 3*d+1=p ∨ 3*d+1=2*p)
    (S : Polynomial ℚ) (hS : ∀ x : ℕ, S.eval (x:ℚ) = ∑ t ∈ Finset.Icc 1 x, (t:ℚ)^(3*d)) :
    p ∣ S.leadingCoeff.den := by
  rw [(powersum_leading (3*d) S hS).2, Rat.inv_natCast_den_of_pos (by omega)]
  rcases hd with hd|hd
  · rw [hd]
  · rw [hd]; exact dvd_mul_left _ _

end OMA.CubicPrime
end

section
namespace OMA.CubicWeights

private theorem small_linear_pow {p h : ℕ} (hp : 5 ≤ p) (hh : 2 ≤ h) :
    3*(h+1) < p^h := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hh
  clear hh
  induction k with
  | zero => simp; nlinarith [Nat.mul_le_mul hp hp]
  | succ k ih =>
    rw [show 2+(k+1) = (2+k)+1 by omega, pow_succ]
    nlinarith [Nat.mul_le_mul (Nat.succ_le_of_lt ih) hp]

private theorem val_growth {p e : ℕ} (hp : 5 ≤ p) (he : 2 ≤ e) :
    (2*e)*p ≤ p^e := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le he
  clear he
  induction k with
  | zero => simp; nlinarith [Nat.mul_le_mul_left p hp]
  | succ k ih =>
    rw [show 2+(k+1) = (2+k)+1 by omega, pow_succ]
    nlinarith [Nat.mul_le_mul_right p ih, Nat.mul_le_mul ih hp]

theorem log_weight_strict {p d j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd : 3*d < 2*p) (hdj : d < j) (hne : j ≠ p) :
    d*(Nat.log p (3*j+1) + padicValNat p j) < j := by
  let : Fact p.Prime := ⟨hp⟩
  have hj : 0 < j := by omega
  have hvD : p^(padicValNat p j) ∣ j := pow_padicValNat_dvd
  have hv := Nat.le_of_dvd hj hvD
  have hpp : 0 < p := hp.pos
  by_cases ht : j < 2*p
  · have hn : ¬p ∣ j := by
      rintro ⟨k,hk⟩
      rcases k with _|k
      · simp_all
      rcases k with _|k
      · simp_all
      · nlinarith [Nat.mul_le_mul_left p (show 2 ≤ k+2 by omega)]
    rw [padicValNat.eq_zero_of_not_dvd hn, add_zero]
    by_cases hsmall : j ≤ 2*d
    · have hl : Nat.log p (3*j+1) < 2 := by
        apply Nat.log_lt_of_lt_pow (by omega)
        nlinarith [Nat.mul_le_mul_left p hp5]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left d (by omega : Nat.log p (3*j+1) ≤ 1)) (by simpa using hdj)
    · have hl : Nat.log p (3*j+1) < 3 := by
        apply Nat.log_lt_of_lt_pow (by omega)
        nlinarith [Nat.mul_le_mul hp5 hp5, Nat.mul_le_mul_left p (Nat.mul_le_mul hp5 hp5)]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left d (by omega : Nat.log p (3*j+1) ≤ 2)) (by omega)
  · let h := j/p
    have hh : 2 ≤ h := by apply (Nat.le_div_iff_mul_le hpp).2; omega
    have lower : h*p ≤ j := Nat.div_mul_le_self _ _
    have upper : j < (h+1)*p := by simpa [h, Nat.mul_comm] using Nat.lt_mul_div_succ j hpp
    have hl : Nat.log p (3*j+1) ≤ h := by
      apply Nat.le_of_lt_succ
      apply Nat.log_lt_of_lt_pow (by omega)
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_right p (small_linear_pow hp5 hh)]
    have hvh : 2*padicValNat p j ≤ h := by
      by_cases two : 2 ≤ padicValNat p j
      · apply (Nat.le_div_iff_mul_le hpp).2
        exact (val_growth hp5 two).trans hv
      · omega
    have cut : 2*(Nat.log p (3*j+1) + padicValNat p j) ≤ 3*h := by omega
    have hhpos : 0 < h := by omega
    nlinarith [Nat.mul_le_mul_left d cut, Nat.mul_lt_mul_of_pos_right hd hhpos]

end OMA.CubicWeights
end

section
open Polynomial Finset
namespace OMA.CubicWeightBound

private theorem scaled_mixed (D r s : ℕ)
    (bound : ∀ t, 0<t → t≤r+s+1 → t∣D) :
    ∃ Z : Polynomial ℤ, ∀ x : ℕ, Z.eval (x:ℤ) = (D:ℤ) *
      ∑ i ∈ Icc 1 x, (i:ℤ)^r * (descPochhammer ℤ s).eval (i:ℤ) := by
  induction r generalizing s with
  | zero =>
    obtain ⟨t,ht⟩ := bound (s+1) (by omega) (by omega)
    obtain ⟨B,hB⟩ := OMA.CubicFactorial.fall_partial_sum s
    refine ⟨C (t:ℤ)*B,?_⟩
    intro x
    simp only [eval_mul,eval_C,hB,pow_zero,one_mul,ht,Nat.cast_mul,Nat.cast_add_one]
    ring
  | succ r ih =>
    obtain ⟨Z,hZ⟩ := ih (s+1) (fun t ht ht' => bound t ht (by omega))
    obtain ⟨U,hU⟩ := ih s (fun t ht ht' => bound t ht (by omega))
    refine ⟨Z+C (s:ℤ)*U,?_⟩
    intro x
    have decomp :
        (∑ i ∈ Icc 1 x, (i:ℤ)^(r+1) * (descPochhammer ℤ s).eval (i:ℤ)) =
        (∑ i ∈ Icc 1 x, (i:ℤ)^r * (descPochhammer ℤ (s+1)).eval (i:ℤ)) +
          (s:ℤ) * ∑ i ∈ Icc 1 x, (i:ℤ)^r * (descPochhammer ℤ s).eval (i:ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [descPochhammer_succ_eval,pow_succ]
      ring
    simp only [eval_add,eval_mul,eval_C,hZ,hU,decomp]
    ring

theorem common_clearers (p K : ℕ) (hp : p.Prime) :
    ∃ g : ℕ, ¬p ∣ g ∧ ∀ t, 0<t → t≤K → t ∣ g*p^(Nat.log p K) := by
  let g := ∏ t ∈ Icc 1 K, (ordCompl[p] t)
  refine ⟨g,?_,?_⟩
  · intro hd
    obtain ⟨t,ht,hpt⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    exact Nat.not_dvd_ordCompl hp (by have := (mem_Icc.mp ht).1; omega) hpt
  · intro t hpos hle
    have hg : (ordCompl[p] t) ∣ g := Finset.dvd_prod_of_mem _ (mem_Icc.mpr ⟨hpos,hle⟩)
    have hv : p^(padicValNat p t) ≤ K := (Nat.le_of_dvd hpos pow_padicValNat_dvd).trans hle
    calc
      t = (ordCompl[p] t) * p^(padicValNat p t) := by
        rw [mul_comm,← Nat.factorization_def t hp]
        exact (Nat.ordProj_mul_ordCompl_eq_self t p).symm
      _ ∣ g*p^(Nat.log p K) := Nat.mul_dvd_mul hg (pow_dvd_pow _ (Nat.le_log_of_pow_le hp.one_lt hv))

theorem crude_power_bound (p k : ℕ) (hp : p.Prime) (S : Polynomial ℚ)
    (hs : ∀ x : ℕ, S.eval (x:ℚ) = ∑ t ∈ Icc 1 x, (t:ℚ)^k)
    (G : Subring (Polynomial ℚ)) (hG : ∀ P, P ∈ G ↔ ∀ i, ¬p ∣ (P.coeff i).den) :
    (p:Polynomial ℚ)^(Nat.log p (k+1)) * S ∈ G := by
  obtain ⟨g,hg,hd⟩ := common_clearers p (k+1) hp
  let D := g*p^(Nat.log p (k+1))
  obtain ⟨Z,hZ⟩ := scaled_mixed D k 0 (by simpa [D] using hd)
  have heq : C (D:ℚ)*S = Z.map (Int.castRingHom ℚ) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℚ))).mono
    rintro x ⟨n,rfl⟩
    change (C (D:ℚ)*S).eval (n:ℚ) = (Z.map (Int.castRingHom ℚ)).eval (n:ℚ)
    have hh := hZ n
    simp only [descPochhammer_zero,eval_one,mul_one] at hh
    have heval : (Z.map (Int.castRingHom ℚ)).eval (n:ℚ) = (Int.castRingHom ℚ) (Z.eval (n:ℤ)) := by
      simp
    rw [eval_mul,eval_C,hs,heval,hh]
    simp
  have intmem : Z.map (Int.castRingHom ℚ) ∈ G := by
    apply (hG _).mpr
    intro i
    simpa only [coeff_map,Int.coe_castRingHom,Rat.den_intCast] using hp.not_dvd_one
  have hg0 : 0 < g := Nat.pos_of_ne_zero (fun h => hg (h ▸ dvd_zero _))
  have invmem : C (g:ℚ)⁻¹ ∈ G := by
    apply (hG _).mpr
    intro i
    rw [coeff_C]
    split_ifs
    · simpa only [Rat.inv_natCast_den_of_pos hg0] using hg
    · simpa using hp.not_dvd_one
  have hm := G.mul_mem invmem intmem
  rw [← heq] at hm
  have eq : C (g:ℚ)⁻¹ * (C (D:ℚ)*S) = (p:Polynomial ℚ)^(Nat.log p (k+1)) * S := by
    dsimp [D]
    rw [Nat.cast_mul,Nat.cast_pow,map_mul,map_pow]
    rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (by exact_mod_cast hg0.ne'),map_one,one_mul]
    simp
  rwa [← eq]

end OMA.CubicWeightBound
end

section
namespace OMA.CubicInput
open Polynomial Finset

theorem large_inputs (p d : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd : 3*d+1=p ∨ 3*d+1=2*p) (S : ℕ → Polynomial ℚ)
    (hs : ∀ j x : ℕ, (S j).eval (x:ℚ) = ∑ t ∈ Icc 1 x, (t:ℚ)^(3*j))
    (G : Subring (Polynomial ℚ)) (hG : ∀ P, P ∈ G ↔ ∀ i, ¬p ∣ (P.coeff i).den) :
    (p:Polynomial ℚ)*S d ∈ G ∧ S d ∉ G ∧ ∀ j, d<j → ∃ e:ℕ,
      d*(e+padicValNat p j)<j ∧ (p:Polynomial ℚ)^e*S j ∈ G := by
  let : Fact p.Prime := ⟨hp⟩
  have logone : Nat.log p (3*d+1) = 1 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      apply Nat.log_lt_of_lt_pow (by omega)
      nlinarith [Nat.mul_le_mul_left p hp5, show 3*d+1 ≤ 2*p by omega]
    · apply Nat.le_log_of_pow_le hp.one_lt
      simp
      omega
  refine ⟨?_,?_,?_⟩
  · simpa only [logone,pow_one] using
      OMA.CubicWeightBound.crude_power_bound p (3*d) hp (S d) (hs d) G hG
  · intro h
    exact (hG _).mp h (S d).natDegree (OMA.CubicPrime.boundary_denom p d hd _ (hs d))
  · intro j hj
    by_cases heq : j=p
    · subst j
      refine ⟨0,?_,?_⟩
      · rw [padicValNat_self]; omega
      · rw [pow_zero,one_mul]
        exact (hG _).mpr (OMA.CubicPrime.exceptional_integral hp (by omega) _ (hs p))
    · exact ⟨Nat.log p (3*j+1), OMA.CubicWeights.log_weight_strict hp hp5 (by omega) hj heq,
        OMA.CubicWeightBound.crude_power_bound p (3*j) hp (S j) (hs j) G hG⟩

end OMA.CubicInput
end

section
open Polynomial Finset
namespace OMA.CubicThree

private theorem recover_integral (k D : ℕ) (S : Polynomial ℚ) (Z : Polynomial ℤ)
    (hs : ∀ x : ℕ, S.eval (x:ℚ) = ∑ t ∈ Icc 1 x, (t:ℚ)^k)
    (hz : Z.eval 0 = 0) (hd : ∀ x : ℤ, Z.eval (x+1)-Z.eval x = D*(x+1)^k) :
    C (D:ℚ)*S = Z.map (Int.castRingHom ℚ) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℚ))).mono
  rintro _ ⟨n,rfl⟩
  change (C (D:ℚ)*S).eval (n:ℚ) = (Z.map (Int.castRingHom ℚ)).eval (n:ℚ)
  have h : Z.eval (n:ℤ) = (D:ℤ)*∑ t ∈ Icc 1 n, (t:ℤ)^k := by
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega),mul_add,← ih]
      push_cast
      linarith [hd n]
  rw [eval_mul,eval_C,hs]
  have hv := Polynomial.eval_map_apply (p:=Z) (Int.castRingHom ℚ) (n:ℤ)
  simp only [Int.coe_castRingHom,Int.cast_natCast] at hv
  rw [hv,h]
  push_cast
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem power_three_1 (S : Polynomial ℚ)
    (hs : ∀ x : ℕ, S.eval (x:ℚ) = ∑ t ∈ Icc 1 x, (t:ℚ)^3) :
    ∃ Z : Polynomial ℤ, C (4:ℚ)*S = Z.map (Int.castRingHom ℚ) ∧ Z.coeff 1 = 0 := by
  let z1 : Polynomial ℤ := (1) * X^2 + (2) * X^3 + (1) * X^4
  refine ⟨z1,recover_integral 3 4 S _ hs ?_ ?_,?_⟩
  · norm_num [z1]
  · intro x
    simp [z1]
    ring
  · norm_num [z1,coeff_X_pow,coeff_C_mul, ← C_eq_intCast]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem power_three_2 (S : Polynomial ℚ)
    (hs : ∀ x : ℕ, S.eval (x:ℚ) = ∑ t ∈ Icc 1 x, (t:ℚ)^6) :
    ∃ Z : Polynomial ℤ, C (42:ℚ)*S = Z.map (Int.castRingHom ℚ) ∧ Z.coeff 1 = 1 := by
  let z2 : Polynomial ℤ := (1) * X^1 + (-7) * X^3 + (21) * X^5 + (21) * X^6 + (6) * X^7
  refine ⟨z2,recover_integral 6 42 S _ hs ?_ ?_,?_⟩
  · norm_num [z2]
  · intro x
    simp [z2]
    ring
  · norm_num [z2,coeff_X_pow,coeff_C_mul, ← C_eq_intCast]

end OMA.CubicThree
end

section
namespace OMA.CubicPrime
open Polynomial Finset

private theorem three_times_integral (j : ℕ) (S : Polynomial ℚ)
    (hs : ∀ x : ℕ, S.eval (x:ℚ) = ∑ t ∈ Icc 1 x, (t:ℚ)^(3*j))
    (G : Subring (Polynomial ℚ)) (hG : ∀ P, P ∈ G ↔ ∀ i, ¬3 ∣ (P.coeff i).den) :
    (3 : Polynomial ℚ)*S ∈ G := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply (hG _).mpr
  intro l
  apply Rat.padicValuation_le_one_iff.mp
  rw [show (3:Polynomial ℚ) = C (3:ℚ) by exact (map_ofNat Polynomial.C 3).symm, coeff_C_mul, faulhaber_form (3*j) S hs]
  simp only [finsetSum_coeff, coeff_monomial, mul_sum]
  apply (Rat.padicValuation 3).map_sum_le
  intro i _
  split
  · let N := (3*j+1).choose i
    have hval := bernoulli_mul_val (p:=3) (i:=i) (H:=3*N) (by decide)
      (fun _ _ => dvd_mul_right 3 N)
    have hdiv := val_div_unit (B:=3*j+1) (by omega : ¬ 3 ∣ 3*j+1) hval
    change Rat.padicValuation 3 (3*(bernoulli' i * (N:ℚ)/(3*j+1:ℕ))) ≤ 1
    rw [show 3*(bernoulli' i * (N:ℚ)/(3*j+1:ℕ)) =
        bernoulli' i * ((3*N:ℕ):ℚ)/(3*j+1:ℕ) by push_cast; ring]
    exact hdiv
  · simp

private theorem three_linear (j : ℕ) (hj : 3 < j) : 2*(1+padicValNat 3 j) < j := by
  let v := padicValNat 3 j
  have hv : 3^v ∣ j := pow_padicValNat_dvd
  have hvle := Nat.le_of_dvd (by omega : 0 < j) hv
  change 2*(1+v)<j
  by_cases low : v ≤ 1
  · interval_cases v
    · omega
    · have h3 : 3 ∣ j := by simpa using hv
      omega
  · have aux (t : ℕ) : 2*(1+(2+t)) < 3^(2+t) := by
      induction t with
      | zero => decide
      | succ t ih =>
        rw [show 2+(t+1) = (2+t)+1 by omega, pow_succ]
        omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ v)
    rw [ht] at hvle ⊢
    exact (aux t).trans_le hvle

/-- The nonintegral power sum at index two is the unique one whose coefficient
denominator per unit of degree attains the critical slope at the prime three. -/
theorem three_inputs (G : Subring (Polynomial ℚ))
    (hG : ∀ P, P ∈ G ↔ ∀ i, ¬3 ∣ (P.coeff i).den)
    (S : ℕ → Polynomial ℚ)
    (hs : ∀ j x : ℕ, (S j).eval (x:ℚ) = ∑ t ∈ Icc 1 x, (t:ℚ)^(3*j)) :
    (∀ j, 0 < j → j < 2 → S j ∈ G) ∧
    (3:Polynomial ℚ)*S 2 ∈ G ∧ S 2 ∉ G ∧
    ∀ j, 2 < j → ∃ e : ℕ, 2*(e+padicValNat 3 j)<j ∧ (3:Polynomial ℚ)^e*S j ∈ G := by
  refine ⟨?_,three_times_integral 2 (S 2) (hs 2) G hG,?_,?_⟩
  · intro j hj h2
    have e : j=1 := by omega
    subst j
    obtain ⟨Z,hZ,_⟩ := OMA.CubicThree.power_three_1 (S 1) (by simpa using hs 1)
    have zm : Z.map (Int.castRingHom ℚ) ∈ G := by
      apply (hG _).mpr
      intro i; simp
    have im : C ((4:ℚ)⁻¹) ∈ G := by
      apply (hG _).mpr
      intro i
      rw [coeff_C]
      split <;> norm_num
    have h := G.mul_mem im zm
    rw [← hZ, ← mul_assoc, ← C_mul] at h
    norm_num at h
    exact h
  · obtain ⟨Z,hZ,h1⟩ := OMA.CubicThree.power_three_2 (S 2) (by simpa using hs 2)
    have e := congrArg (fun Q : Polynomial ℚ => Q.coeff 1) hZ
    simp only [coeff_C_mul, coeff_map, h1, map_one] at e
    have val : (S 2).coeff 1 = 1/42 := by linarith
    intro h
    have v := (hG _).mp h 1
    rw [val] at v
    norm_num at v
  · intro j hj
    by_cases e : j = 3
    · subst j
      refine ⟨0, ?_, ?_⟩
      · have : Fact (Nat.Prime 3) := ⟨by decide⟩
        norm_num [padicValNat.self]
      · rw [pow_zero, one_mul]
        exact (hG _).mpr (exceptional_integral (by decide : Nat.Prime 3) le_rfl (S 3) (hs 3))
    · exact ⟨1, three_linear j (by omega), by simpa using three_times_integral j (S j) (hs j) G hG⟩

end OMA.CubicPrime
end

section
namespace OMA.CubicLog
open PowerSeries Finset

private theorem subst_exp_coeff (H : PowerSeries (Polynomial ℚ)) (hH : constantCoeff H = 0)
    {i n : ℕ} (hi : i ≤ n) :
    coeff i ((exp (Polynomial ℚ)).subst H) =
    ∑ k ∈ range (n+1), Polynomial.C ((k.factorial:ℚ)⁻¹) * coeff i (H^k) := by
  have hsub : HasSubst H := HasSubst.of_constantCoeff_zero hH
  rw [coeff_subst' hsub]
  rw [finsum_eq_sum_of_support_subset _ (s:=range (n+1))]
  · apply sum_congr rfl
    intro k _
    simp [smul_eq_mul, one_div, Polynomial.algebraMap_eq]
  · intro k hk
    by_contra h
    have hik : i < k := by have := mt mem_range.mpr h; omega
    have hx : (X : PowerSeries (Polynomial ℚ)) ^ k ∣ H ^ k := pow_dvd_pow_of_dvd (X_dvd_iff.mpr hH) k
    exact hk (by simp [X_pow_dvd_iff.mp hx i hik])

private theorem coeff_mul_exp (B H : PowerSeries (Polynomial ℚ)) (hH : constantCoeff H = 0)
    (n : ℕ) : coeff n (B * ((exp (Polynomial ℚ)).subst H)) =
    ∑ k ∈ range (n+1), Polynomial.C ((k.factorial:ℚ)⁻¹) * coeff n (B*H^k) := by
  rw [coeff_mul]
  calc
    _ = ∑ ij ∈ antidiagonal n, ∑ k ∈ range (n+1),
        Polynomial.C ((k.factorial:ℚ)⁻¹) * (coeff ij.1 B * coeff ij.2 (H^k)) := by
      apply sum_congr rfl
      intro ij hij
      rw [subst_exp_coeff H hH (by have := mem_antidiagonal.mp hij; omega : ij.2 ≤ n), mul_sum]
      apply sum_congr rfl
      intro k _; ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [coeff_mul, mul_sum]

private theorem ode_unique {F E A : PowerSeries (Polynomial ℚ)}
    (hf : derivative _ F = A*F) (he : derivative _ E = A*E)
    (hc : constantCoeff F = constantCoeff E) : F = E := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa using hc
    | succ n =>
      have c (Y : PowerSeries (Polynomial ℚ)) (hy : derivative _ Y = A*Y) :
          coeff (n+1) Y * (n+1) =
            ∑ ij ∈ antidiagonal n, coeff ij.1 A * coeff ij.2 Y := by
        simpa only [coeff_derivative, coeff_mul] using congrArg (coeff n) hy
      apply mul_right_cancel₀ (b:=(n+1 : Polynomial ℚ)) (by exact_mod_cast Nat.succ_ne_zero n)
      rw [c F hf, c E he]
      apply sum_congr rfl
      intro ij hij
      rw [ih ij.2 (by have := mem_antidiagonal.mp hij; omega)]

private theorem ps_leibniz {R : Type*} [CommRing R] (B E : PowerSeries R) :
    derivative R (B*E) = B * derivative R E + E * derivative R B := (derivative R).leibniz B E

/-- The formal antiderivative with constant term zero has an exponential expansion
of a normalized series with a prescribed factor B. -/
theorem logarithmic_split (F A B : PowerSeries (Polynomial ℚ))
    (hf0 : constantCoeff F = 1) (hb0 : constantCoeff B = 1)
    (hf : derivative _ F = A*F) :
    ∃ H : PowerSeries (Polynomial ℚ), constantCoeff H = 0 ∧
      derivative _ H = A - derivative _ B * B.invOfUnit 1 ∧
      ∀ n, coeff n F = ∑ k ∈ range (n+1),
        Polynomial.C ((k.factorial:ℚ)⁻¹) * coeff n (B*H^k) := by
  let R := Polynomial ℚ
  let I := B.invOfUnit 1
  let T := A - derivative R B * I
  let H : PowerSeries R := mk (fun j => Polynomial.C ((j:ℚ)⁻¹) * coeff (j-1) T)
  have hH0 : constantCoeff H = 0 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [H]
  have hD : derivative R H = T := by
    ext n
    rw [coeff_derivative]
    simp only [H, coeff_mk, Nat.succ_sub_one, Nat.cast_add_one]
    have hcast : (n+1 : R) = Polynomial.C ((n:ℚ)+1) := by simp [R]
    rw [hcast, mul_right_comm, ← Polynomial.C_mul, inv_mul_cancel₀ (by positivity), Polynomial.C_1, one_mul]
  have hBI : B*I = 1 := B.mul_invOfUnit 1 hb0
  let E : PowerSeries R := (exp R).subst H
  have hsub : HasSubst H := HasSubst.of_constantCoeff_zero hH0
  have hE : derivative R E = E * T := by
    rw [show derivative R E = derivative R ((exp R).subst H) by rfl, derivative_subst hsub, derivative_exp, hD]
  have he0 : constantCoeff E = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simpa [E,R] using subst_exp_coeff H hH0 (n:=0) (i:=0) le_rfl
  have hfull : F = B*E := by
    apply ode_unique hf
    · calc
        derivative R (B*E) = B * derivative R E + E * derivative R B := ps_leibniz B E
        _ = _ := by
          rw [hE]; dsimp only [T]
          linear_combination -(E * derivative R B) * hBI
    · rw [map_mul, hf0, hb0, he0, one_mul]
  exact ⟨H, hH0, hD, fun n => hfull ▸ coeff_mul_exp B H hH0 n⟩

end OMA.CubicLog
end

section
namespace OMA.CubicLog
open Finset PowerSeries

private theorem inverse_coeff_mem {R : Type*} [CommRing R]
    (G : Subring R) (B : PowerSeries R) (hB : constantCoeff B = 1)
    (hmem : ∀ i, coeff i B ∈ G) : ∀ i, coeff i (B.invOfUnit 1) ∈ G := by
  let b : PowerSeries G := mk (fun j => ⟨coeff j B,hmem j⟩)
  have b0 : constantCoeff b = 1 := by
    apply Subtype.ext
    simpa [b,constantCoeff_mk] using hB
  have hb : PowerSeries.map G.subtype b = B := by
    apply PowerSeries.ext
    intro i
    simp [b, coeff_map]
  have hinv : PowerSeries.map G.subtype (b.invOfUnit 1) = B.invOfUnit 1 := by
    have h1 := congrArg (PowerSeries.map G.subtype) (b.mul_invOfUnit 1 b0)
    rw [map_mul, hb, map_one] at h1
    calc
      _ = B.invOfUnit 1 * (B * PowerSeries.map G.subtype (b.invOfUnit 1)) := by
        rw [← mul_assoc, B.invOfUnit_mul 1 hB, one_mul]
      _ = _ := by rw [h1, mul_one]
  intro i
  rw [← hinv, coeff_map]
  exact (coeff i (b.invOfUnit 1)).property

theorem deriv_inverse_coeff_mem {R : Type*} [CommRing R]
    (G : Subring R) (B : PowerSeries R) (hB : constantCoeff B = 1)
    (hmem : ∀ i, coeff i B ∈ G) :
    ∀ i, coeff i (derivative R B * B.invOfUnit 1) ∈ G := by
  intro i
  rw [coeff_mul]
  apply G.sum_mem
  intro ij _
  rw [coeff_derivative]
  exact G.mul_mem (G.mul_mem (hmem _) (G.add_mem (natCast_mem G _) G.one_mem))
    (inverse_coeff_mem G B hB hmem _)

theorem low_log_terms_vanish {R : Type*} [CommRing R] (F A B : PowerSeries R)
    (d : ℕ) (hb : ∀ i < d, coeff i B = coeff i F)
    (hB : constantCoeff B = 1) (hf : derivative R F = A*F) :
    ∀ i, i+1 < d → coeff i (A - derivative R B * B.invOfUnit 1) = 0 := by
  have e : A - derivative R B * B.invOfUnit 1 = (A*B - derivative R B) * B.invOfUnit 1 := by
    rw [sub_mul, mul_assoc, B.mul_invOfUnit 1 hB, mul_one]
  intro i hi
  rw [e, coeff_mul]
  apply sum_eq_zero
  intro uv huv
  have uv' := mem_antidiagonal.mp huv
  suffices h : coeff uv.1 (A*B - derivative R B) = 0 by rw [h, zero_mul]
  rw [map_sub, coeff_derivative, hb _ (by omega), ← coeff_derivative, hf, sub_eq_zero, coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro jk hjk
  rw [hb _ (by have := mem_antidiagonal.mp hjk; omega)]

end OMA.CubicLog
end

section
namespace OMA.CubicLog
open Finset PowerSeries

/-- Splitting the Newton generating series at its integral initial segment yields
an exponential with a controlled logarithmic derivative. -/
theorem cubic_log_data (Q S : ℕ → Polynomial ℚ) (q0 : Q 0 = 1)
    (hnewt : ∀ n, Polynomial.C ((n+1 : ℕ):ℚ) * Q (n+1) =
      ∑ j ∈ range (n+1), Q (n-j) * S (j+1))
    (G : Subring (Polynomial ℚ)) (d : ℕ) (hd : 0 < d) (hq : ∀ j < d, Q j ∈ G) :
    ∃ B H : PowerSeries (Polynomial ℚ), ∃ U : ℕ → Polynomial ℚ,
      coeff 0 B = 1 ∧ (∀ i, coeff i B ∈ G) ∧
      (∀ i < d, coeff i H = 0) ∧ (∀ n, U n ∈ G) ∧
      (∀ n, Polynomial.C ((n+1 : ℕ):ℚ) * coeff (n+1) H = S (n+1) - U n) ∧
      ∀ n, Q n = ∑ k ∈ range (n+1), Polynomial.C ((k.factorial:ℚ)⁻¹) * coeff n (B*H^k) := by
  let F : PowerSeries (Polynomial ℚ) := mk Q
  let A : PowerSeries (Polynomial ℚ) := mk fun n => S (n+1)
  let B : PowerSeries (Polynomial ℚ) := mk fun n => if n < d then Q n else 0
  have f0 : constantCoeff F = 1 := q0
  have b0 : constantCoeff B = 1 := by simpa [B, constantCoeff_mk, hd] using q0
  have bmem (i : ℕ) : coeff i B ∈ G := by
    simp only [B, coeff_mk]
    split
    · next h => exact hq i h
    · exact G.zero_mem
  have dF : derivative _ F = A*F := by
    apply PowerSeries.ext
    intro n
    rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [F, A, coeff_mk]
    simpa only [Nat.cast_add_one, map_add, map_natCast, map_one, mul_comm] using hnewt n
  obtain ⟨H,h0,dh,hexp⟩ := logarithmic_split F A B f0 b0 dF
  let U (n : ℕ) := coeff n (derivative _ B * B.invOfUnit 1)
  have hrel (n : ℕ) : Polynomial.C ((n+1 : ℕ):ℚ) * coeff (n+1) H = S (n+1)-U n := by
    have e := congrArg (coeff n) dh
    simpa only [coeff_derivative, map_sub, A, coeff_mk, U, Nat.cast_add_one, map_add, map_natCast, map_one, mul_comm] using e
  refine ⟨B,H,U,?_,bmem,?_,deriv_inverse_coeff_mem G B b0 bmem,hrel,fun n => by simpa [F] using hexp n⟩
  · simpa using b0
  · rintro (_|i) hi
    · simpa using h0
    · have van := low_log_terms_vanish F A B d (fun n hn => by simp [B,F,hn]) b0 dF i hi
      rw [← dh, coeff_derivative] at van
      exact (mul_eq_zero.mp van).resolve_right (by exact_mod_cast (Nat.succ_ne_zero i))

end OMA.CubicLog
end

section
namespace OMA.CubicWeights
open Finset PowerSeries

private theorem advance {R : Type*} [CommRing R] (G : Subring R) {p a : R} (hp : p ∈ G)
    {u v : ℕ} (ha : p^u*a ∈ G) (huv : u ≤ v) : p^v*a ∈ G := by
  rw [← Nat.sub_add_cancel huv, pow_add, mul_assoc]
  exact G.mul_mem (G.pow_mem hp _) ha

private theorem product_weight {R : Type*} [CommRing R] (G : Subring R) {p a b : R}
    (hp : p ∈ G) {u v w : ℕ} (ha : p^u*a ∈ G) (hb : p^v*b ∈ G) (hw : u+v ≤ w) :
    p^w*(a*b) ∈ G := by
  apply advance G hp (u := u+v) _ hw
  have := G.mul_mem ha hb
  convert this using 1
  rw [pow_add]
  ring

/-- The coefficient of B*H^k has one unit of spare denominator weight at md when k<m. -/
theorem convolution_weights {R : Type*} [CommRing R] (G : Subring R) {p : R} (hp : p ∈ G)
    (B H : PowerSeries R) (d : ℕ) (hd : 0 < d)
    (hB : ∀ n, coeff n B ∈ G)
    (hH : ∀ j, coeff j H = 0 ∨ ∃ w : ℕ, w*d ≤ j ∧
      (w*d=j → w=1 ∧ j=d) ∧ p^w*coeff j H ∈ G) (k : ℕ) :
    (∀ n, p^(n/d)*coeff n (B*H^k) ∈ G) ∧
    ∀ m, k < m → p^(m-1)*coeff (m*d) (B*H^k) ∈ G := by
  induction k with
  | zero =>
    constructor
    · intro n; simpa using G.mul_mem (G.pow_mem hp (n/d)) (hB n)
    · intro m _; simpa using G.mul_mem (G.pow_mem hp (m-1)) (hB (m*d))
  | succ k ih =>
    have term {i j : ℕ} (m : ℕ) (hm : i+j=m*d) (hk : k+1 < m) :
        p^(m-1)*(coeff i (B*H^k)*coeff j H) ∈ G := by
      rcases hH j with hj | ⟨w, hw, hcrit, hG⟩
      · simp [hj]
      have hi := Nat.div_mul_le_self i d
      have hle : (i/d+w)*d ≤ m*d := by rw [Nat.add_mul]; omega
      have hl := Nat.le_of_mul_le_mul_right hle hd
      by_cases hs : i/d+w < m
      · exact product_weight G hp (ih.1 i) hG (by omega)
      have he : i/d + w = m := by omega
      have he' := congrArg (· * d) he
      rw [Nat.add_mul] at he'
      obtain ⟨hw1,hjd⟩ := hcrit (by omega)
      subst w
      subst j
      have hm' : i = (m-1)*d := by
        have hu : i/d = m-1 := by omega
        rw [← hu]; omega
      have hprev := ih.2 (m-1) (by omega)
      rw [← hm'] at hprev
      exact product_weight G hp hprev hG (by omega)
    constructor
    · intro n
      rw [pow_succ, ← mul_assoc, coeff_mul, Finset.mul_sum]
      apply G.sum_mem
      intro ⟨i,j⟩ hij
      have h : i+j=n := by simpa using hij
      rcases hH j with hj | ⟨w,hw,_,hg⟩
      · simp [hj]
      have hle : (i/d+w)*d ≤ n := by rw [Nat.add_mul]; have := Nat.div_mul_le_self i d; omega
      exact product_weight G hp (ih.1 i) hg ((Nat.le_div_iff_mul_le hd).mpr hle)
    · intro m hm
      rw [pow_succ, ← mul_assoc, coeff_mul, Finset.mul_sum]
      apply G.sum_mem
      intro ij hij
      exact term m (by simpa using hij) hm

/-- The least possible degree in B*H^k is kd, where the coefficient is H_d^k. -/
theorem convolution_start {R : Type*} [CommRing R] (B H : PowerSeries R) (d : ℕ)
    (hB : coeff 0 B = 1) (hH : ∀ j < d, coeff j H = 0) (k : ℕ) :
    (∀ n < k*d, coeff n (B*H^k) = 0) ∧
    coeff (k*d) (B*H^k) = (coeff d H)^k := by
  induction k with
  | zero => simp [hB]
  | succ k ih =>
    constructor
    · intro n hn
      rw [pow_succ, ← mul_assoc, coeff_mul]
      apply sum_eq_zero
      intro ⟨i,j⟩ hij
      have he : i+j=n := by simpa using hij
      rw [Nat.succ_mul] at hn
      by_cases hi : i < k*d
      · simp [ih.1 i hi]
      · simp [hH j (by omega)]
    · rw [pow_succ, ← mul_assoc, coeff_mul, Nat.succ_mul]
      rw [sum_eq_single (k*d,d)]
      · rw [ih.2, pow_succ]
      · intro ⟨i,j⟩ hij hn
        have he : i+j=k*d+d := by simpa using hij
        by_cases hi : i < k*d
        · simp [ih.1 i hi]
        · have hj : j < d := by
            by_contra! hj
            apply hn
            exact Prod.ext (by omega) (by omega)
          simp [hH j hj]
      · simp

end OMA.CubicWeights
end

section
namespace OMA.CubicWeights
open Finset PowerSeries

private theorem factorial_ratio {k m : ℕ} (h : k ≤ m) :
    ∃ z : ℕ, ((m.factorial : ℕ) : Polynomial ℚ) * Polynomial.C ((k.factorial : ℚ)⁻¹) =
      (z : Polynomial ℚ) := by
  obtain ⟨z,hz⟩ := Nat.factorial_dvd_factorial h
  refine ⟨z, ?_⟩
  have eq : (m.factorial : ℚ) * (k.factorial : ℚ)⁻¹ = (z : ℚ) := by
    rw [hz, Nat.cast_mul]
    field_simp
  simpa using congrArg (Polynomial.C : ℚ → Polynomial ℚ) eq

private theorem weighted_integral (G : Subring (Polynomial ℚ)) (p a : Polynomial ℚ)
    {m k e : ℕ} (hk : k ≤ m) (ha : p^e*a ∈ G) :
    p^e*(m.factorial : Polynomial ℚ)*(Polynomial.C ((k.factorial:ℚ)⁻¹)*a) ∈ G := by
  obtain ⟨z,hz⟩ := factorial_ratio hk
  have h := G.mul_mem (natCast_mem G z) ha
  convert h using 1
  rw [← hz]
  ring

/-- After multiplying the exponential coefficient by p^m m!, it is integral.
At exact multiples of d its residue is the m-th power of the residue of p H_d. -/
theorem exponential_weights (G : Subring (Polynomial ℚ)) (p : Polynomial ℚ) (hp : p ∈ G)
    (B H : PowerSeries (Polynomial ℚ)) (F : ℕ → Polynomial ℚ) (d : ℕ) (hd : 0 < d)
    (hB : ∀ n, coeff n B ∈ G) (hB0 : coeff 0 B = 1)
    (hzero : ∀ j < d, coeff j H = 0)
    (hH : ∀ j, coeff j H = 0 ∨ ∃ w : ℕ, w*d ≤ j ∧
      (w*d=j → w=1 ∧ j=d) ∧ p^w*coeff j H ∈ G)
    (hF : ∀ n, F n = ∑ k ∈ range (n+1),
      Polynomial.C ((k.factorial:ℚ)⁻¹) * coeff n (B*H^k)) :
    (∀ n, p^(n/d)*((n/d).factorial : Polynomial ℚ)*F n ∈ G) ∧
    ∀ m, ∃ E ∈ G, p^m*(m.factorial : Polynomial ℚ)*F (m*d) =
      (p * coeff d H)^m + p*E := by
  have hbound := convolution_weights G hp B H d hd hB hH
  have hstart := convolution_start B H d hB0 hzero
  constructor
  · intro n
    rw [hF, mul_sum]
    apply G.sum_mem
    intro k _
    by_cases hk : k ≤ n/d
    · exact weighted_integral G p _ hk ((hbound k).1 n)
    · have hlt := (Nat.div_lt_iff_lt_mul hd).mp (lt_of_not_ge hk)
      simp [(hstart k).1 n hlt]
  · intro m
    let s := range (m*d+1)
    let A (k : ℕ) := Polynomial.C ((k.factorial:ℚ)⁻¹) * coeff (m*d) (B*H^k)
    have hm : m ∈ s := by
      apply Finset.mem_range.mpr
      have h : m * 1 ≤ m*d := Nat.mul_le_mul_left m hd
      omega
    have hcenter : (m.factorial:Polynomial ℚ)*A m = (coeff d H)^m := by
      dsimp [A]
      rw [(hstart m).2, ← mul_assoc]
      have hh : ((m.factorial:ℕ):Polynomial ℚ)*Polynomial.C ((m.factorial:ℚ)⁻¹) = 1 := by
        have hh' : (m.factorial:ℚ)*(m.factorial:ℚ)⁻¹=1 := mul_inv_cancel₀ (by positivity)
        simpa using congrArg (Polynomial.C : ℚ → Polynomial ℚ) hh'
      rw [hh, one_mul]
    have hsum : F (m*d) = ∑ k ∈ s, A k := hF (m*d)
    by_cases hm0 : m=0
    · subst m
      refine ⟨0, G.zero_mem, ?_⟩
      have hc : constantCoeff B = 1 := by simpa using hB0
      simpa [A, s, hc] using hsum
    let E := ∑ k ∈ s.erase m, p^(m-1)*(m.factorial:Polynomial ℚ)*A k
    have he : E ∈ G := by
      apply G.sum_mem
      intro k hk
      have hne := (mem_erase.mp hk).1
      by_cases hkm : k < m
      · exact weighted_integral G p _ hkm.le ((hbound k).2 m hkm)
      · have hlt := Nat.mul_lt_mul_of_pos_right (show m < k by omega) hd
        simp [A, (hstart k).1 (m*d) hlt]
    refine ⟨E, he, ?_⟩
    have hpow : p^m = p*p^(m-1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
    rw [hsum, mul_sum, ← sum_erase_add _ _ hm, mul_pow, ← hcenter]
    dsimp [E]
    rw [mul_sum]
    have hrest :
        (∑ k ∈ s.erase m, p^m*(m.factorial:Polynomial ℚ)*A k) =
        ∑ k ∈ s.erase m, p*(p^(m-1)*(m.factorial:Polynomial ℚ)*A k) := by
      apply sum_congr rfl
      intro k _
      rw [hpow]; ring
    rw [hrest]
    ring

end OMA.CubicWeights
end

section
namespace OMA.CubicInput
open Polynomial

private theorem prime_unit_inverse {p j : ℕ} (hp : p.Prime) (hj : 0<j) (hu : ¬p ∣ j)
    (G : Subring (Polynomial ℚ)) (hG : ∀ P, P∈G ↔ ∀ i, ¬p∣(P.coeff i).den) :
    C (j:ℚ)⁻¹ ∈ G := by
  apply (hG _).mpr
  intro i
  rw [coeff_C]; split_ifs
  · simpa only [Rat.inv_natCast_den_of_pos hj] using hu
  · simpa using hp.not_dvd_one

private theorem correct_division (p j e : ℕ) (hp : p.Prime) (hj : 0<j)
    (G : Subring (Polynomial ℚ)) (hG : ∀ P, P∈G ↔ ∀ i, ¬p ∣ (P.coeff i).den)
    (S U H : Polynomial ℚ) (hU : U ∈ G) (he : C (j:ℚ)*H = S-U)
    (hS : (p:Polynomial ℚ)^e*S ∈ G) : (p:Polynomial ℚ)^(e+padicValNat p j) * H ∈ G := by
  let u := ordCompl[p] j
  have hu : 0<u := Nat.ordCompl_pos p hj.ne'
  have hu' : ¬p ∣ u := Nat.not_dvd_ordCompl hp hj.ne'
  have huj : (p:ℚ)^(padicValNat p j)*(u:ℚ) = (j:ℚ) := by
    exact_mod_cast (show p^(padicValNat p j)*u = j by
      rw [← Nat.factorization_def j hp]; exact Nat.ordProj_mul_ordCompl_eq_self j p)
  have ei : C (u:ℚ)⁻¹ * C (j:ℚ) = (p:Polynomial ℚ)^padicValNat p j := by
    rw [← map_mul, ← huj]
    have x : (u:ℚ)⁻¹ * ((p:ℚ)^padicValNat p j * (u:ℚ)) = (p:ℚ)^padicValNat p j := by
      field_simp
    rw [x,map_pow,Polynomial.C_eq_natCast]
  have hsub := G.sub_mem hS (G.mul_mem (G.pow_mem (natCast_mem G p) e) hU)
  rw [← mul_sub,← he] at hsub
  have hm := G.mul_mem (prime_unit_inverse hp hu hu' G hG) hsub
  rw [pow_add, ← ei]
  convert hm using 1; ring

theorem normalized_log_weights (p d : ℕ) (hp : p.Prime) (hd : 0<d) (hdp : d<p)
    (G : Subring (Polynomial ℚ)) (hG : ∀ P, P∈G ↔ ∀ i, ¬p∣(P.coeff i).den)
    (H S U : ℕ → Polynomial ℚ) (hU : ∀ n, U n∈G)
    (hrel : ∀ n, C ((n+1:ℕ):ℚ) * H (n+1) = S (n+1)-U n)
    (hzero : ∀ j<d, H j=0)
    (hSd : (p:Polynomial ℚ)*S d∈G) (hbad : S d∉G)
    (htail : ∀ j, d<j → ∃ e:ℕ, d*(e+padicValNat p j)<j ∧ (p:Polynomial ℚ)^e*S j ∈G) :
    ((p:Polynomial ℚ)*H d ∈ G) ∧ H d ∉ G ∧
    ∀ j, H j=0 ∨ ∃ w : ℕ, w*d ≤ j ∧ (w*d=j → w=1 ∧ j=d) ∧
      (p:Polynomial ℚ)^w*H j∈G := by
  have shift (j : ℕ) (hj : 0<j) : C (j:ℚ)*H j = S j-U (j-1) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ j)] using hrel (j-1)
  have noc : ¬p ∣ d := Nat.not_dvd_of_pos_of_lt hd hdp
  have edge : (p:Polynomial ℚ)*H d ∈ G := by
    have h := correct_division p d 1 hp hd G hG (S d) (U (d-1)) (H d) (hU _) (shift d hd)
      (by simpa using hSd)
    simpa only [padicValNat.eq_zero_of_not_dvd noc,add_zero,pow_one] using h
  refine ⟨edge,?_,?_⟩
  · intro hh
    apply hbad
    have hmul := G.mul_mem (natCast_mem G d) hh
    rw [← Polynomial.C_eq_natCast,shift d hd] at hmul
    simpa using G.add_mem hmul (hU (d-1))
  · intro j
    rcases lt_trichotomy j d with h|rfl|h
    · exact Or.inl (hzero j h)
    · exact Or.inr ⟨1,by omega,fun _ => ⟨rfl,rfl⟩,by simpa using edge⟩
    · obtain ⟨e,he,hmem⟩ := htail j h
      rw [mul_comm] at he
      exact Or.inr ⟨e+padicValNat p j,he.le,(fun eq => False.elim (he.ne eq)),
        correct_division p j e hp (by omega) G hG _ _ _ (hU _) (shift j (by omega)) hmem⟩

end OMA.CubicInput
end

section
namespace OMA.CubicInput
open Polynomial Finset

theorem odd_coefficient_data (p : ℕ) (hp : p.Prime) (hp3 : 3≤p)
    (Q : ℕ → Polynomial ℚ) (hQ : OMA.S_oeis_a203484.IsQ 3 Q)
    (G : Subring (Polynomial ℚ)) (hG : ∀ P, P∈G ↔ ∀ i, ¬p ∣ (P.coeff i).den) :
    ∃ d : ℕ, 0<d ∧ ∃ V : Polynomial ℚ, V∈G ∧ C (p:ℚ)⁻¹*V ∉ G ∧
      (∀ n, (p:Polynomial ℚ)^(n/d)*((n/d).factorial:Polynomial ℚ)*Q n ∈ G) ∧
      ∀ m, ∃ E ∈ G, (p:Polynomial ℚ)^m*(m.factorial:Polynomial ℚ)*Q (m*d) = V^m+(p:Polynomial ℚ)*E := by
  obtain ⟨S,hs,hearly⟩ := OMA.CubicPrime.power_sums_with_integrality
  obtain ⟨d,hd,hdp,hprev,hedge,hbad,htail⟩ :
      ∃ d : ℕ, 0<d ∧ d<p ∧ (∀ j, 0<j → j<d → S j ∈ G) ∧
        (p:Polynomial ℚ)*S d∈G ∧ S d∉G ∧ ∀ j, d<j → ∃ e : ℕ,
          d*(e+padicValNat p j)<j ∧ (p:Polynomial ℚ)^e*S j∈G := by
    by_cases h3 : p = 3
    · subst p
      exact ⟨2,by decide,by decide,OMA.CubicPrime.three_inputs G hG S hs⟩
    · have hp4 : p ≠ 4 := by rintro rfl; norm_num at hp
      have hp5 : 5 ≤ p := by omega
      have hnod : ¬3 ∣ p := by
        intro e
        rcases (Nat.dvd_prime hp).mp e with h|h <;> omega
      have ex : ∃ d, 3*d+1=p ∨ 3*d+1=2*p := by
        by_cases h : p%3 = 1
        · exact ⟨(p-1)/3,Or.inl (by omega)⟩
        · exact ⟨(2*p-1)/3,Or.inr (by omega)⟩
      obtain ⟨d,hd⟩ := ex
      exact ⟨d,by omega,by omega,fun j hj hjd => (hG _).mpr (hearly p d j hp hp5 hd hj hjd),
        large_inputs p d hp hp5 hd S hs G hG⟩
  have hunit (m : ℕ) (hm : 0 < m) (hmd : m < d) : C (m:ℚ)⁻¹ ∈ G :=
    OMA.CubicPrime.unit_inverse_constant hp hm (by omega) G hG
  have before := (OMA.CubicFactorial.first_nonintegral_of_newton hQ hd G S (fun j => hs (j+1))
    hprev hbad hunit).2
  have hn := OMA.CubicFactorial.newton_polynomial hQ S (fun j => hs (j+1))
  obtain ⟨B,H,U,hB0,hB,hzero,hU,hrel,hF⟩ :=
    OMA.CubicLog.cubic_log_data Q S hQ.1 hn G d hd before
  obtain ⟨hV,hHbad,hw⟩ := normalized_log_weights p d hp hd hdp G hG
    (fun i => PowerSeries.coeff i H) S U hU hrel hzero hedge hbad htail
  obtain ⟨up,low⟩ := OMA.CubicWeights.exponential_weights G (p:Polynomial ℚ) (natCast_mem G p)
    B H Q d hd hB hB0 hzero hw hF
  refine ⟨d,hd,_,hV,?_,up,low⟩
  have e : C (p:ℚ)⁻¹ * ((p:Polynomial ℚ)*PowerSeries.coeff d H) = PowerSeries.coeff d H := by
    rw [← mul_assoc,← Polynomial.C_eq_natCast,← map_mul,inv_mul_cancel₀ (by exact_mod_cast hp.ne_zero),map_one,one_mul]
  rwa [e]

end OMA.CubicInput
end

section
namespace OMA.CubicPrime
open Polynomial WithZero

private theorem quotient_integral_iff {p : ℕ} [Fact p.Prime] (x : ℚ) :
    Rat.padicValuation p ((p:ℚ)⁻¹ * x) ≤ 1 ↔ Rat.padicValuation p x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have he : (p:ℚ)⁻¹*x = x/(p:ℚ) := by ring
  rw [he, map_div₀, Rat.padicValuation_self, div_le_one₀ exp_pos]
  rw [show Rat.padicValuation p x = exp (-padicValRat p x) by simp [Rat.padicValuation,hx]]
  rw [← exp_zero, exp_le_exp, exp_lt_exp]
  omega

/-- A primitive p-integral polynomial remains primitive after raising to any
power, because its reduction in the residue field is a nonzero polynomial. -/
theorem primitive_power {p : ℕ} (hp : p.Prime) (G : Subring (Polynomial ℚ))
    (hG : ∀ P, P ∈ G ↔ ∀ i : ℕ, ¬p ∣ (P.coeff i).den) {P : Polynomial ℚ}
    (hP : P ∈ G) (hprim : C (p:ℚ)⁻¹ * P ∉ G) (m : ℕ) : C (p:ℚ)⁻¹ * P^m ∉ G := by
  let : Fact p.Prime := ⟨hp⟩
  let v := Rat.padicValuation p
  let A := v.valuationSubring
  let inc : A →+* ℚ := A.toSubring.subtype
  let red := IsLocalRing.residue A
  have liftP : P ∈ lifts inc := (lifts_iff_coeff_lifts _).mpr fun i =>
    ⟨⟨P.coeff i, Rat.padicValuation_le_one_iff.mpr ((hG _).mp hP i)⟩, rfl⟩
  obtain ⟨Q,rfl⟩ := (mem_lifts _).mp liftP
  have criterion (q : Polynomial A) :
      C (p:ℚ)⁻¹ * q.map inc ∈ G ↔ q.map red = 0 := by
    rw [hG]
    constructor
    · intro h
      ext i
      rw [coeff_map,coeff_zero]
      apply (IsLocalRing.residue_eq_zero_iff _).mpr
      apply (v.mem_maximalIdeal_iff).mpr
      apply (quotient_integral_iff (p := p) _).mp
      apply Rat.padicValuation_le_one_iff.mpr
      change ¬p ∣ ((p:ℚ)⁻¹ * inc (q.coeff i)).den
      simpa only [coeff_C_mul,coeff_map] using h i
    · intro h i
      rw [coeff_C_mul,coeff_map]
      apply Rat.padicValuation_le_one_iff.mp
      apply (quotient_integral_iff (p := p) _).mpr
      apply (v.mem_maximalIdeal_iff).mp
      apply (IsLocalRing.residue_eq_zero_iff _).mp
      have hc := congrArg (fun f : Polynomial (IsLocalRing.ResidueField A) => f.coeff i) h
      simpa only [coeff_map,coeff_zero] using hc
  have hn : Q.map red ≠ 0 := fun h => hprim ((criterion Q).mpr h)
  intro hc
  have h := (criterion (Q^m)).mp (by simpa only [Polynomial.map_pow] using hc)
  rw [Polynomial.map_pow] at h
  exact pow_ne_zero m hn h

end OMA.CubicPrime
end

section
namespace OMA.CubicDenominators
open Polynomial OMA.S_oeis_a203484

private theorem clears_iff (r : ℚ) (D : ℕ) :
    r.den ∣ D ↔ (D : ℚ)*r ∈ Set.range (Int.castRingHom ℚ) := by
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨(k:ℤ)*r.num, ?_⟩
    change (((k:ℤ)*r.num : ℤ):ℚ) = _ 
    rw [hk, Nat.cast_mul]
    push_cast
    have e : (r.num : ℚ) = r * r.den :=
      (div_eq_iff (by exact_mod_cast r.den_nz)).mp (Rat.num_div_den r)
    rw [e]
    ring
  · rintro ⟨z,hz⟩
    change (z:ℚ) = (D:ℚ)*r at hz
    by_cases hD : D = 0
    · simp [hD]
    have eq : r = (z:ℚ)*(D:ℚ)⁻¹ := by
      apply (eq_mul_inv_iff_mul_eq₀ (by exact_mod_cast hD)).mpr
      rw [hz,mul_comm]
    rw [eq]
    simpa only [Rat.den_intCast, Rat.inv_natCast_den_of_pos (Nat.pos_of_ne_zero hD),one_mul]
      using Rat.mul_den_dvd (z:ℚ) ((D:ℚ)⁻¹)

theorem denominator_dvd_iff (Q : ℕ → Polynomial ℚ) (n D : ℕ) :
    gfact Q n ∣ D ↔ Polynomial.C (D:ℚ)*Q n ∈ lifts (Int.castRingHom ℚ) := by
  rw [lifts_iff_coeff_lifts]
  simp only [coeff_C_mul, ← clears_iff]
  constructor
  · intro h j
    by_cases hj : j ≤ (Q n).natDegree
    · exact (Finset.dvd_lcm (Finset.mem_range.mpr (by omega : j < (Q n).natDegree + 1))).trans h
    · simp [coeff_eq_zero_of_natDegree_lt (by omega : (Q n).natDegree < j)]
  · intro h
    exact Finset.lcm_dvd fun j _ => h j

private theorem discrete_difference {s : ℕ} {Q : ℕ → Polynomial ℚ} (hQ : IsQ s Q) (n : ℕ) :
    Q (n+1) - (Q (n+1)).comp (X-1) = X^s * Q n := by
  apply Polynomial.eq_of_infinite_eval_eq
  let f : ℕ → ℚ := fun k => (k+1:ℕ)
  have f_inj : Function.Injective f := by
    intro i j e
    change ((i+1:ℕ):ℚ) = ((j+1:ℕ):ℚ) at e
    exact Nat.add_right_cancel (Nat.cast_injective (R:=ℚ) e)
  apply (Set.infinite_range_of_injective f_inj).mono
  rintro _ ⟨k,rfl⟩
  change (Q (n+1) - (Q (n+1)).comp (X-1)).eval ((k+1:ℕ):ℚ) =
    (X^s * Q n).eval ((k+1:ℕ):ℚ)
  simp only [eval_sub, eval_comp, eval_X, eval_one, eval_mul, eval_pow, Nat.cast_add_one,
    add_sub_cancel_right]
  rw [← Nat.cast_add_one, hQ.2 n (k+1), hQ.2 n k, Finset.sum_Icc_succ_top (by omega)]
  ring

theorem gfact_dvd_succ {s : ℕ} {Q : ℕ → Polynomial ℚ} (hQ : IsQ s Q) (n : ℕ) :
    gfact Q n ∣ gfact Q (n+1) := by
  let D := gfact Q (n+1)
  have h := (denominator_dvd_iff Q (n+1) D).mp (dvd_refl D)
  obtain ⟨Z,hZ⟩ := (mem_lifts _).mp h
  have e : (Z - Z.comp (X-1)).map (Int.castRingHom ℚ) =
      (Polynomial.C (D:ℚ)*Q n)*X^s := by
    rw [Polynomial.map_sub, map_comp, hZ, Polynomial.map_sub, map_X, Polynomial.map_one,
      mul_comp, C_comp, ← mul_sub, discrete_difference hQ]
    ring
  apply (denominator_dvd_iff Q n D).mpr
  rw [lifts_iff_coeff_lifts]
  intro j
  refine ⟨(Z - Z.comp (X-1)).coeff (j+s), ?_⟩
  simpa [coeff_map, coeff_mul_X_pow] using congrArg (fun P : Polynomial ℚ => P.coeff (j+s)) e

theorem gfact_dvd_of_le {s : ℕ} {Q : ℕ → Polynomial ℚ} (hQ : IsQ s Q)
    {m n : ℕ} (hmn : m ≤ n) : gfact Q m ∣ gfact Q n := by
  induction hmn with
  | refl => exact dvd_refl _
  | step h ih => exact ih.trans (gfact_dvd_succ hQ _)

end OMA.CubicDenominators
end

section
namespace OMA.CubicPrime
open Polynomial Finset WithZero

private theorem rat_integral_iff_nonneg {p : ℕ} (hp : p.Prime) (x : ℚ) :
    (¬p ∣ x.den) ↔ 0 ≤ padicValRat p x := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hx : x = 0
  · simp [hx,hp.not_dvd_one]
  rw [← Rat.padicValuation_le_one_iff]
  rw [show Rat.padicValuation p x = exp (-padicValRat p x) by simp [Rat.padicValuation,hx]]
  rw [← exp_zero, exp_le_exp]
  omega

private theorem nat_scale_iff {p D : ℕ} (hp : p.Prime) (hD : D ≠ 0) (x : ℚ) :
    (¬p ∣ ((D:ℚ)*x).den) ↔ padicValNat p x.den ≤ padicValNat p D := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hx : x = 0
  · simp [hx,hp.not_dvd_one]
  rw [rat_integral_iff_nonneg hp, padicValRat.mul (by exact_mod_cast hD) hx, padicValRat.of_nat]
  by_cases hd : p ∣ x.den
  · have hn : ¬p ∣ x.num.natAbs := by
      intro h
      have h' := Nat.dvd_gcd h hd
      rw [x.reduced.gcd_eq_one] at h'
      exact hp.not_dvd_one h'
    change 0 ≤ (padicValNat p D : ℤ) + ((padicValNat p x.num.natAbs : ℤ) - padicValNat p x.den) ↔ _
    rw [padicValNat.eq_zero_of_not_dvd hn]
    omega
  · have h := (rat_integral_iff_nonneg hp x).mp hd
    rw [padicValNat.eq_zero_of_not_dvd hd]
    omega

/-- A natural scalar clears all p-denominators exactly when its p-order dominates
the p-order of the least common denominator. -/
theorem nat_scale_gfact_iff {p D : ℕ} (hp : p.Prime) (hD : D ≠ 0)
    (G : Subring (Polynomial ℚ)) (hG : ∀ P, P ∈ G ↔ ∀ i : ℕ, ¬p ∣ (P.coeff i).den)
    (Q : ℕ → Polynomial ℚ) (n : ℕ) :
    (D : Polynomial ℚ) * Q n ∈ G ↔
      padicValNat p (OMA.S_oeis_a203484.gfact Q n) ≤ padicValNat p D := by
  rw [hG, ← Nat.factorization_def _ hp, OMA.S_oeis_a203484.gfact,
      Finset.factorization_lcm (fun i _ => Rat.den_nz _) p, Finset.sup_le_iff]
  have hcoeff (i : ℕ) : (((D:Polynomial ℚ)*Q n).coeff i) = (D:ℚ)*(Q n).coeff i := by
    rw [← map_natCast (Polynomial.C : ℚ →+* Polynomial ℚ) D, coeff_C_mul]
  constructor
  · intro h i _
    rw [Nat.factorization_def _ hp]
    exact (nat_scale_iff hp hD _).mp (hcoeff i ▸ h i)
  · intro h i
    rw [hcoeff, nat_scale_iff hp hD]
    by_cases hi : i < (Q n).natDegree + 1
    · simpa only [Nat.factorization_def _ hp] using h i (mem_range.mpr hi)
    · simp [coeff_eq_zero_of_natDegree_lt (show (Q n).natDegree < i by omega)]

/-- A primitive residue at all multiples of d gives the exact denominator at
every index, using divisibility along the denominator sequence. -/
theorem exponential_gfact_order {p d : ℕ} (hp : p.Prime) (_hd : 0 < d)
    (G : Subring (Polynomial ℚ)) (hG : ∀ P, P ∈ G ↔ ∀ i : ℕ, ¬p ∣ (P.coeff i).den)
    (Q : ℕ → Polynomial ℚ) (P : Polynomial ℚ)
    (hP : P ∈ G) (hprim : C (p:ℚ)⁻¹ * P ∉ G)
    (hmono : ∀ {a b : ℕ}, a ≤ b → OMA.S_oeis_a203484.gfact Q a ∣ OMA.S_oeis_a203484.gfact Q b)
    (hu : ∀ n, (p:Polynomial ℚ)^(n/d)*((n/d).factorial : Polynomial ℚ)*Q n ∈ G)
    (hex : ∀ m, ∃ E ∈ G, (p:Polynomial ℚ)^m*(m.factorial : Polynomial ℚ)*Q (m*d) =
      P^m + (p:Polynomial ℚ)*E)
    (n : ℕ) : padicValNat p (OMA.S_oeis_a203484.gfact Q n) =
      n/d + padicValNat p ((n/d).factorial) := by
  let : Fact p.Prime := ⟨hp⟩
  have hD (m k : ℕ) : p^k * m.factorial ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) (Nat.factorial_ne_zero _)
  have hv (m k : ℕ) : padicValNat p (p^k * m.factorial) = k + padicValNat p m.factorial := by
    rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) (Nat.factorial_ne_zero _), padicValNat.pow,
      padicValNat_self, mul_one]
  have hcancel : C (p:ℚ)⁻¹ * (p:Polynomial ℚ) = 1 := by
    rw [← map_natCast (Polynomial.C : ℚ →+* Polynomial ℚ) p, ← map_mul,
      inv_mul_cancel₀ (by exact_mod_cast hp.ne_zero), map_one]
  have low (m : ℕ) : m + padicValNat p m.factorial ≤ padicValNat p (OMA.S_oeis_a203484.gfact Q (m*d)) := by
    cases m with
    | zero => simp
    | succ k =>
      by_contra! hlt
      have hle : padicValNat p (OMA.S_oeis_a203484.gfact Q ((k+1)*d)) ≤
          padicValNat p (p^k*(k+1).factorial) := by rw [hv]; omega
      have hmul := (nat_scale_gfact_iff hp (hD (k+1) k) G hG Q ((k+1)*d)).mpr hle
      obtain ⟨E,hE,he⟩ := hex (k+1)
      have heq : (p:Polynomial ℚ)*((p^k*(k+1).factorial:ℕ):Polynomial ℚ)*Q ((k+1)*d) =
          P^(k+1)+(p:Polynomial ℚ)*E := by
        rw [← he, pow_succ, Nat.cast_mul, Nat.cast_pow]; ring
      have hdiff : C (p:ℚ)⁻¹ * P^(k+1) =
          ((p^k*(k+1).factorial:ℕ):Polynomial ℚ)*Q ((k+1)*d) - E := by
        calc
          _ = C (p:ℚ)⁻¹ * ((p:Polynomial ℚ) * ((p^k*(k+1).factorial:ℕ):Polynomial ℚ) *
              Q ((k+1)*d) - (p:Polynomial ℚ)*E) := by rw [heq, add_sub_cancel_right]
          _ = _ := by rw [mul_sub, mul_assoc (p:Polynomial ℚ), ←mul_assoc, hcancel, one_mul,
                          ←mul_assoc, hcancel, one_mul]
      exact primitive_power hp G hG hP hprim (k+1) (hdiff ▸ G.sub_mem hmul hE)
  apply le_antisymm
  · rw [← hv (n/d) (n/d)]
    apply (nat_scale_gfact_iff hp (hD _ _) G hG Q n).mp
    simpa only [Nat.cast_mul, Nat.cast_pow] using hu n
  · apply (low (n/d)).trans
    apply (padicValNat_dvd_iff_le (OMA.R_oeis_a203484_R1.g_ne Q n)).mp
    exact pow_padicValNat_dvd.trans (hmono (Nat.div_mul_le_self n d))

end OMA.CubicPrime
end

section
namespace OMA.CubicPrime

private theorem order_le_of_dvd {p a b : ℕ} (hp : p.Prime) (hb : b ≠ 0) (hab : a ∣ b) :
    padicValNat p a ≤ padicValNat p b := by
  let : Fact p.Prime := ⟨hp⟩
  exact (padicValNat_dvd_iff_le hb).mp (pow_padicValNat_dvd.trans hab)

/-- Pointwise p-order formulas imply integral generalized binomial coefficients. -/
theorem divides_add_of_orders (g : ℕ → ℕ) (hne : ∀ n, g n ≠ 0)
    (hbinary : ∀ n, padicValNat 2 (g n) = padicValNat 2 (4^n*n.factorial))
    (hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ d : ℕ, 0 < d ∧
      ∀ n, padicValNat p (g n) = n/d + padicValNat p ((n/d).factorial))
    (a b : ℕ) : g a * g b ∣ g (a+b) := by
  apply (Nat.factorization_prime_le_iff_dvd (mul_ne_zero (hne _) (hne _)) (hne _)).mp
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  simp only [Nat.factorization_def _ hp, padicValNat.mul (hne _) (hne _)]
  by_cases h2 : p = 2
  · subst p
    rw [hbinary,hbinary,hbinary]
    have hpos (k : ℕ) : 4^k*k.factorial ≠ 0 := by positivity
    rw [← padicValNat.mul (hpos _) (hpos _)]
    apply order_le_of_dvd Nat.prime_two (hpos _)
    rw [pow_add]
    have h := Nat.mul_dvd_mul_left (4^a*4^b) (Nat.factorial_mul_factorial_dvd_factorial_add a b)
    convert h using 1
    ring
  · obtain ⟨d,_,h⟩ := hodd p hp h2
    rw [h,h,h]
    have hs : a/d + b/d ≤ (a+b)/d := Nat.div_add_div_le_add_div
    have hf := (Nat.factorial_mul_factorial_dvd_factorial_add (a/d) (b/d)).trans
      (Nat.factorial_dvd_factorial hs)
    have hh := order_le_of_dvd hp (Nat.factorial_ne_zero _) hf
    rw [padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at hh
    omega

end OMA.CubicPrime
end

section
/-- The coefficient denominators of the cubic generalized factorial family
give integral generalized binomial coefficients at all indices. -/
theorem OMA.solution : OMA.R_oeis_a203484_R1.H2 := by
  intro Q hQ a b
  apply OMA.CubicPrime.divides_add_of_orders (OMA.S_oeis_a203484.gfact Q)
    (OMA.R_oeis_a203484_R1.g_ne Q) (OMA.CubicFactorial.binary_denominator_formula Q hQ) _ a b
  intro p hp h2
  obtain ⟨G,hG⟩ := OMA.CubicPrime.p_integral_polys hp
  obtain ⟨d,hd,V,hV,hprim,hu,hex⟩ :=
    OMA.CubicInput.odd_coefficient_data p hp (by have := hp.two_le; omega) Q hQ G hG
  exact ⟨d,hd,OMA.CubicPrime.exponential_gfact_order hp hd G hG Q V hV hprim
    (fun h => OMA.CubicDenominators.gfact_dvd_of_le hQ h) hu hex⟩
end
