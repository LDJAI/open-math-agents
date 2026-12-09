import Mathlib

/-!
# A finite-window obstruction for MO 153544

This file verifies the combinatorial core of a counterexample strategy for
Left to Solve problem `mo-153544`.

The two functions are the expected graded dimensions of
`k[x,y] / (y^2)` and `k[x,y] / (y^2, x^(N+1) * y)`.  The first is eventually
the constant Hilbert polynomial `2`; the second is eventually the constant
Hilbert polynomial `1`; and they agree through every prescribed finite window.

This is partial progress, not a submitted solution: the missing end-to-end step
is to realize these functions as Mathlib's `m`-adic Hilbert functions of the
localized quotient rings and prove all local/Noetherian/primary/dimension facts.
-/

namespace OMA.Mo153544

def freeHilbert (n : ℕ) : ℕ := if n = 0 then 1 else 2

def truncatedHilbert (N n : ℕ) : ℕ :=
  if n = 0 then 1 else if n ≤ N + 1 then 2 else 1

theorem agree_through (N n : ℕ) (hn : n ≤ N) :
    truncatedHilbert N n = freeHilbert n := by
  simp only [truncatedHilbert, freeHilbert]
  split <;> simp_all
  omega

theorem free_eventually_two (n : ℕ) (hn : 1 ≤ n) :
    freeHilbert n = 2 := by
  simp [freeHilbert, Nat.ne_of_gt hn]

theorem truncated_eventually_one (N n : ℕ) (hn : N + 1 < n) :
    truncatedHilbert N n = 1 := by
  simp [truncatedHilbert, Nat.ne_of_gt (by omega : 0 < n), Nat.not_le_of_gt hn]

theorem finite_window_does_not_determine_tail (N : ℕ) :
    (∀ n ≤ N, truncatedHilbert N n = freeHilbert n) ∧
      (∀ n, N + 1 < n → truncatedHilbert N n = 1) ∧
      (∀ n, 1 ≤ n → freeHilbert n = 2) := by
  exact ⟨agree_through N, truncated_eventually_one N, free_eventually_two⟩

theorem tails_are_distinct (N : ℕ) :
    truncatedHilbert N (N + 2) ≠ freeHilbert (N + 2) := by
  rw [truncated_eventually_one N (N + 2) (by omega)]
  rw [free_eventually_two (N + 2) (by omega)]
  decide

#print axioms finite_window_does_not_determine_tail
#print axioms tails_are_distinct

end OMA.Mo153544
