import OMAStatements.S_mo_210037

open OMA.S_mo_210037 Finset

namespace OMA.WeylHalfFrequency

private lemma char_half (k : ℕ) : e ((k : ℝ) / 2) = (-1 : ℂ) ^ k := by
  unfold e
  rw [← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma char_xy (x y : ℕ) :
    e (1 / 2 * (x : ℝ) * (y : ℝ) ^ 3) = ((-1 : ℂ) ^ y ^ 3) ^ x := by
  rw [← pow_mul, ← char_half]
  congr 1
  push_cast
  ring

private lemma pair_sum (z : ℂ) (n : ℕ) (hz : z ^ 2 = 1) :
    ∑ x ∈ Icc 1 (2 * n), z ^ x = n * (z + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, show 2 * n + 2 = (2 * n + 1) + 1 by omega,
      sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), ih]
    have he : z ^ (2 * n) = 1 := by rw [pow_mul, hz, one_pow]
    simp [pow_succ, he, Nat.cast_succ]
    linear_combination hz

private lemma parity_cube (y : ℕ) : (-1 : ℂ) ^ y ^ 3 = (-1 : ℂ) ^ y := by
  rcases Nat.even_or_odd y with h | h
  · rw [h.neg_one_pow, (h.pow_of_ne_zero (by decide : 3 ≠ 0)).neg_one_pow]
  · rw [h.neg_one_pow, (show Odd (y ^ 3) from h.pow).neg_one_pow]

private lemma exact_sum (n m : ℕ) :
    S (1/2) (2 * n : ℕ) (2 * m + 1 : ℕ) = (2 * n * m : ℂ) := by
  simp only [S, Nat.floor_natCast, char_xy, parity_cube]
  rw [sum_comm]
  have hz (y : ℕ) : ((-1 : ℂ) ^ y) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  simp_rw [fun y => pair_sum _ n (hz y), mul_add]
  rw [sum_add_distrib, ← mul_sum, sum_Icc_succ_top (by omega),
    pair_sum (-1) m (by norm_num)]
  have ho : Odd (2 * m + 1) := ⟨m, rfl⟩
  simp [ho.neg_one_pow, Nat.card_Icc]
  ring

private lemma complete_sum :
    (∑ x ∈ Icc 1 (2 : ℕ), ∑ y ∈ Icc 1 (2 : ℕ), e ((1 : ℝ) / 2 * x * (y : ℝ)^3)) = 2 := by
  simp_rw [char_xy, parity_cube]
  norm_num [Finset.sum_Icc_succ_top]

/-- At the interior frequency 1/2, the signed error on 2n by 2n+1 is n. -/
theorem half_error (n : ℕ) :
    S (1/2) (2 * n : ℕ) (2 * n + 1 : ℕ) -
      major 1 2 0 (2 * n : ℕ) (2 * n + 1 : ℕ) = (n : ℂ) := by
  rw [exact_sum, major]
  simp only [Int.cast_one, Nat.cast_ofNat]
  rw [complete_sum]
  simp only [zero_mul, e,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, intervalIntegral.integral_const,
    Algebra.smul_def]
  push_cast
  ring

/-- With both lower endpoints changed to zero, the signed error is instead minus n. -/
theorem zero_endpoint_error (n : ℕ) :
    S (1/2) (2 * n : ℕ) (2 * n + 1 : ℕ) -
      (2 : ℂ)⁻¹ ^ 2 *
      (∑ x ∈ Icc 1 (2 : ℕ), ∑ y ∈ Icc 1 (2 : ℕ), e ((1 : ℝ) / 2 * x * (y : ℝ)^3)) *
      (∫ x in (0 : ℝ)..(2 * n), ∫ y in (0 : ℝ)..(2 * n + 1), e (0 * x * y^3))
      = -(n : ℂ) := by
  rw [exact_sum, complete_sum]
  simp only [zero_mul, e, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    intervalIntegral.integral_const, Algebra.smul_def]
  push_cast
  ring

end OMA.WeylHalfFrequency
