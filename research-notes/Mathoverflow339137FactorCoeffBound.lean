import FormalConjectures.Mathoverflow.«339137»

/-!
# A coefficient bound toward MathOverflow 339137

Every coefficient of either nonnegative monic factor lies in the interval `[0, 1]`.
This is the strongest immediate coefficient-wise consequence of a zero-one product;
the open obstacle is upgrading strict positivity to equality with one.
-/

open scoped Polynomial
open Polynomial

namespace Mathoverflow339137

theorem factor_coeff_mem_unitInterval
    (P Q R : ℝ[X]) (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ c ∈ P.coeffs, 0 ≤ c) (hq : ∀ c ∈ Q.coeffs, 0 ≤ c)
    (h : R = P * Q) (hR : IsZeroOne R) :
    (∀ n, P.coeff n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n, Q.coeff n ∈ Set.Icc (0 : ℝ) 1) := by
  have hPnonneg : ∀ n, 0 ≤ P.coeff n := by
    intro n
    by_cases hn : P.coeff n = 0
    · simp [hn]
    · exact hp _ (Polynomial.coeff_mem_coeffs hn)
  have hQnonneg : ∀ n, 0 ≤ Q.coeff n := by
    intro n
    by_cases hn : Q.coeff n = 0
    · simp [hn]
    · exact hq _ (Polynomial.coeff_mem_coeffs hn)
  have hRle : ∀ n, R.coeff n ≤ 1 := by
    intro n
    by_cases hn : R.coeff n = 0
    · simp [hn]
    · have hm : R.coeff n ∈ ({1} : Finset ℝ) :=
        hR (Polynomial.coeff_mem_coeffs hn)
      have heq : R.coeff n = 1 := by simpa using hm
      simpa [heq]
  constructor
  · intro n
    refine ⟨hPnonneg n, ?_⟩
    have hterm : P.coeff n * Q.coeff Q.natDegree ≤
        (P * Q).coeff (n + Q.natDegree) := by
      rw [Polynomial.coeff_mul]
      apply Finset.single_le_sum
        (s := Finset.HasAntidiagonal.antidiagonal (n + Q.natDegree))
        (f := fun x : ℕ × ℕ => P.coeff x.1 * Q.coeff x.2)
        (a := (n, Q.natDegree))
      · intro x hx
        exact mul_nonneg (hPnonneg x.1) (hQnonneg x.2)
      · simp
    rw [hQ.coeff_natDegree, mul_one] at hterm
    exact hterm.trans (by simpa [h] using hRle (n + Q.natDegree))
  · intro n
    refine ⟨hQnonneg n, ?_⟩
    have hterm : P.coeff P.natDegree * Q.coeff n ≤
        (P * Q).coeff (P.natDegree + n) := by
      rw [Polynomial.coeff_mul]
      apply Finset.single_le_sum
        (s := Finset.HasAntidiagonal.antidiagonal (P.natDegree + n))
        (f := fun x : ℕ × ℕ => P.coeff x.1 * Q.coeff x.2)
        (a := (P.natDegree, n))
      · intro x hx
        exact mul_nonneg (hPnonneg x.1) (hQnonneg x.2)
      · simp
    rw [hP.coeff_natDegree, one_mul] at hterm
    exact hterm.trans (by simpa [h] using hRle (P.natDegree + n))

#print axioms factor_coeff_mem_unitInterval

end Mathoverflow339137

