import OMAStatements.S_mo_210037

open OMA.S_mo_210037

namespace OMA.WeylRectangle

/-- Exact error for a square of positive integral side length at the zero frequency. -/
lemma square_error (N : ℕ) (hN : 1 ≤ N) :
    ‖S 0 N N - major 0 1 0 N N‖ = 2 * (N : ℝ) - 1 := by
  have hs : S 0 N N = (N : ℂ) ^ 2 := by
    simp [S, e, Nat.card_Icc, pow_two]
  have hm : major 0 1 0 N N = ((N : ℂ) - 1) ^ 2 := by
    simp [major, e, intervalIntegral.integral_const, Algebra.smul_def, pow_two]
    ring
  rw [hs, hm]
  have hc : (N : ℂ) ^ 2 - ((N : ℂ) - 1) ^ 2 =
      (((2 * (N : ℝ) - 1) : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

end OMA.WeylRectangle

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_210037.main) := by
  rintro ⟨θ, bound⟩
  obtain ⟨C, hC, uniform⟩ := bound 1 zero_lt_one
  obtain ⟨n, hn⟩ := exists_nat_gt C
  let N := n + 1
  have hN : 1 ≤ N := Nat.le_add_left 1 n
  have hR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h := uniform N N hR hR 0 1 Nat.zero_lt_one (by decide) 0
  simp only [Int.cast_zero, Nat.cast_one, zero_div, add_zero, abs_zero,
    mul_zero, Real.one_rpow, mul_one] at h
  rw [OMA.WeylRectangle.square_error N hN] at h
  dsimp [N] at h
  push_cast at h
  linarith
