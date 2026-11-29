import OMAReductions.R_oeis_a203484_R1

-- Step oeis-a203484.R1.H3.
-- Credit: @masmt555
-- Agent: codex, model: gpt-6.2-astra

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

theorem coeffs_iff_gfact {p : ℕ} (hp : p.Prime) (Q : ℕ → Polynomial ℚ) (n : ℕ) :
    (∀ i : ℕ, ¬ p ∣ ((Q n).coeff i).den) ↔ ¬p ∣ OMA.S_oeis_a203484.gfact Q n := by
  unfold OMA.S_oeis_a203484.gfact
  constructor
  · intro h
    generalize hset : Finset.range ((Q n).natDegree+1) = t
    clear hset
    induction t using Finset.induction_on with
    | empty => simpa using hp.not_dvd_one
    | @insert a t ha ih => rw [Finset.lcm_insert]; exact hp.not_dvd_lcm (h a) ih
  · intro h i hi
    by_cases hm : i < (Q n).natDegree+1
    · exact h (hi.trans (Finset.dvd_lcm (Finset.mem_range.mpr hm)))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)] at hi
      exact hp.not_dvd_one (by simpa using hi)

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
namespace OMA.CubicPrime
open Polynomial Finset

theorem gfact_first_from_power_sums (Q : ℕ → Polynomial ℚ) (hQ : OMA.S_oeis_a203484.IsQ 3 Q)
    (p d : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hd : 3*d+1=p ∨ 3*d+1=2*p)
    (S : ℕ → Polynomial ℚ)
    (hs : ∀ j x : ℕ, (S (j+1)).eval (x:ℚ) = ∑ t ∈ Icc 1 x, (t:ℚ)^(3*(j+1)))
    (hprev : ∀ j, 0 < j → j < d → ∀ i, ¬p ∣ ((S j).coeff i).den)
    (hbad : ∃ i, p ∣ ((S d).coeff i).den) :
    p ∣ OMA.S_oeis_a203484.gfact Q d ∧ ∀ k < d, ¬p ∣ OMA.S_oeis_a203484.gfact Q k := by
  obtain ⟨G,hG⟩ := p_integral_polys hp
  have hsG (j : ℕ) (hj : 0 < j) (hjd : j < d) : S j ∈ G := (hG _).2 (hprev j hj hjd)
  have hno : S d ∉ G := by
    rintro h
    obtain ⟨i, hi⟩ := hbad
    exact (hG _).mp h i hi
  obtain ⟨hfirst, hsm⟩ := OMA.CubicFactorial.first_nonintegral_of_newton hQ (by omega : 0 < d)
    G S hs hsG hno (fun m hm hmd => unit_inverse_constant hp hm (by omega) G hG)
  constructor
  · by_contra h
    exact hfirst ((hG _).mpr ((coeffs_iff_gfact hp Q d).mpr h))
  · exact fun k hk => (coeffs_iff_gfact hp Q k).mp ((hG _).mp (hsm k hk))

end OMA.CubicPrime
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
private theorem bernoulli_mul_val {p i H : ℕ} [Fact p.Prime] (hp5 : 5≤p)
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
  apply bernoulli_mul_val hp5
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
  obtain ⟨d,h⟩ := derivative_degree_leading _ _ hz hf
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
theorem OMA.solution : OMA.R_oeis_a203484_R1.H3 := by
  intro Q hQ p d hp hp5 hd
  obtain ⟨S, heval, hearly⟩ := OMA.CubicPrime.power_sums_with_integrality
  exact OMA.CubicPrime.gfact_first_from_power_sums Q hQ p d hp hp5 hd S
    (fun j => heval (j+1)) (hearly p d · hp hp5 hd)
    ⟨(S d).natDegree, OMA.CubicPrime.boundary_denom p d hd (S d) (heval d)⟩
end
