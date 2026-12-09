import FormalConjectures.ErdosProblems.«472»

/-! Finite greedy extensions for Ulam’s prime sequence (Erdős 472). -/

namespace Erdos472.FiniteRuns

/-- Two seeds, followed by an arithmetic progression of difference x. -/
def terms (x y : ℕ) : ℕ → ℕ
  | 0 => x + 1
  | k + 1 => y + k * x + 1

/-- Simultaneous primality forces the actual greedy choices for L steps. -/
theorem greedy_prefix {x y L : ℕ} (hx : 0 < x) (hxy : x < y)
    (hxprime : Nat.Prime (x+1))
    (hpattern : ∀ k ≤ L, Nat.Prime (y + k*x + 1)) :
    InitialPrimeSegment 2 (terms x y) ∧
    ∀ k < L, IsLeast {r | EligibleNextPrime (terms x y) (k+1) (k+2) r}
      (terms x y (k+2)) := by
  constructor
  · refine ⟨by decide, ?_, ?_⟩
    · intro i hi
      interval_cases i
      · exact hxprime
      · simpa [terms] using hpattern 0 (Nat.zero_le L)
    · intro i j hij hj
      have hi : i = 0 := by omega
      have hj' : j = 1 := by omega
      subst i; subst j
      simpa [terms] using hxy
  · intro k hk
    have step : terms x y (k+2) = terms x y (k+1) + (x+1) - 1 := by
      change y + (k+1)*x + 1 = y + k*x + 1 + (x+1) - 1
      rw [Nat.succ_mul]
      omega
    constructor
    · refine ⟨hpattern (k+1) (by omega), ?_, 0, by omega, step⟩
      rw [step]
      omega
    · intro r hr
      obtain ⟨_, _, i, _, hi⟩ := hr
      have lower : x+1 ≤ terms x y i := by
        cases i with
        | zero => exact le_rfl
        | succ j => simp only [terms]; omega
      omega

/-- A fixed two-prime seed cannot continue taking its smallest increment forever. -/
theorem first_stride_bound {x y L : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hpattern : ∀ k ≤ L, Nat.Prime (y + k*x + 1)) : L < y+1 := by
  by_contra! h
  have hp := hpattern (y+1) h
  have he : y + (y+1)*x + 1 = (y+1)*(x+1) := by ring
  rw [he] at hp
  have hd : y+1 ∣ (y+1)*(x+1) := dvd_mul_right _ _
  rcases (Nat.dvd_prime hp).mp hd with h1 | h2
  · omega
  · nlinarith

/-- Starting with 211 and 409, the least allowed increment is used eight times. -/
theorem eight_steps :
    InitialPrimeSegment 2 (terms 210 408) ∧
    ∀ k < 8, IsLeast {r | EligibleNextPrime (terms 210 408) (k+1) (k+2) r}
      (terms 210 408 (k+2)) := by
  apply greedy_prefix (x := 210) (y := 408) (L := 8) (by norm_num) (by norm_num) (by norm_num)
  intro k hk
  interval_cases k <;> norm_num

#print axioms eight_steps
#print axioms first_stride_bound
#print axioms greedy_prefix
end Erdos472.FiniteRuns
