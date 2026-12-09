import Mathlib.Data.Finsupp.Order
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import OMAStatements.S_mo_198423

namespace OMA.S_mo_198423

open scoped BigOperators

set_option maxHeartbeats 1000000 in
theorem main_k_one : ∀ M N : ℕ, 0 < M → M < N →
    ∀ B : Fin 1 → Fin 1 → ℕ, hasMargins N B →
    (N.choose M : ℚ) ^ (2 * (1 : ℤ) - (1 : ℤ) ^ 2) ≤
      ∑ A ∈ lowerMatrices M B, ∏ i, ∏ j,
        ((B i j).choose (A i j).val : ℚ) /
          ((N - B i j).choose (M - (A i j).val) : ℚ) := by
  intro M N hM hMN B hB
  classical
  have hB00 : B 0 0 = N := by
    simpa [hasMargins] using hB.1 0
  let A : Fin 1 → Fin 1 → Fin (M + 1) := fun _ _ => ⟨M, by omega⟩
  let term : (Fin 1 → Fin 1 → Fin (M + 1)) → ℚ := fun C =>
    ∏ i, ∏ j, ((B i j).choose (C i j).val : ℚ) /
      ((N - B i j).choose (M - (C i j).val) : ℚ)
  have hAmem : A ∈ lowerMatrices M B := by
    simp [lowerMatrices, A, hasMargins, hB00, hMN.le]
  have hterm_nonneg : ∀ C, 0 ≤ term C := by
    intro C
    dsimp [term]
    apply Finset.prod_nonneg
    intro i hi
    apply Finset.prod_nonneg
    intro j hj
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc
    (N.choose M : ℚ) ^ (2 * (1 : ℤ) - (1 : ℤ) ^ 2) = N.choose M := by
      change (N.choose M : ℚ) ^ (1 : ℤ) = (N.choose M : ℚ)
      simp
    _ = term A := by simp [term, A, hB00]
    _ ≤ ∑ A' ∈ lowerMatrices M B, term A' := by
      exact Finset.single_le_sum (fun C hC => hterm_nonneg C) hAmem

end OMA.S_mo_198423
