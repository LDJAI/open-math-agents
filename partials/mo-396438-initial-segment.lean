import OMAStatements.S_mo_396438

namespace OMA.S_mo_396438

/-- Before the first possible division, the sequence walks through
`1, 1, 2, 2, ..., i, i`. -/
theorem initial_segment (i n : ℕ) (hn : 0 < n) (hlt : n < 2 * (i + 1)) :
    a i n = (n + 1) / 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => omega
    | 1 => simp [a]
    | k + 2 =>
      have hprev : a i (k + 1) = (k + 2) / 2 :=
        ih (k + 1) (by omega) (by omega) (by omega)
      rw [a, hprev]
      have hpos : 0 < (k + 2) / 2 := by omega
      have hsmall : (k + 2) / 2 < i + 1 := by omega
      rw [if_neg (Nat.not_dvd_of_pos_of_lt hpos hsmall)]
      omega

/-- Every positive target at most the divisor occurs in the explicit initial
segment. This is a finite prefix result, not the conjectured recurrence. -/
theorem initial_hit (i m : ℕ) (hm : 0 < m) (hle : m ≤ i + 1) :
    ∃ n : ℕ, 0 < n ∧ n < 2 * (i + 1) ∧ a i n = m := by
  refine ⟨2 * m - 1, by omega, by omega, ?_⟩
  rw [initial_segment i (2 * m - 1) (by omega) (by omega)]
  omega

/-- Targets strictly below the divisor occur at least twice before the first
division. -/
theorem initial_two_hits (i m : ℕ) (hm : 0 < m) (hle : m ≤ i) :
    a i (2 * m - 1) = m ∧ a i (2 * m) = m := by
  constructor
  · rw [initial_segment i (2 * m - 1) (by omega) (by omega)]
    omega
  · rw [initial_segment i (2 * m) (by omega) (by omega)]
    omega

#print axioms initial_segment
#print axioms initial_hit
#print axioms initial_two_hits

end OMA.S_mo_396438
