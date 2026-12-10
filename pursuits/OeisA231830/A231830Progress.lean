import Mathlib

/-!
# A231830 squarefreeness: checked partial lemmas

This file intentionally does not claim the open squarefreeness conjecture.  It
records algebraic invariants used by the proof and counterexample searches.
-/

namespace A231830Progress

def a : ℕ → ℕ
  | 0 => 1
  | 1 => 5
  | n + 2 => (a (n + 1) - 1) * (a (n + 1)) ^ 2 + 1

theorem a_pos (n : ℕ) : 0 < a n := by
  cases n with
  | zero => decide
  | succ n =>
      cases n with
      | zero => decide
      | succ n =>
          change 0 < (a (n + 1) - 1) * a (n + 1) ^ 2 + 1
          omega

theorem coprime_consecutive (n : ℕ) : Nat.Coprime (a (n + 1)) (a (n + 2)) := by
  change Nat.Coprime (a (n + 1)) ((a (n + 1) - 1) * a (n + 1) ^ 2 + 1)
  rw [show (a (n + 1) - 1) * a (n + 1) ^ 2 + 1 =
      1 + ((a (n + 1) - 1) * a (n + 1)) * a (n + 1) by ring]
  rw [Nat.coprime_add_mul_right_right]
  exact Nat.coprime_one_right _

theorem prime_not_dvd_consecutive {p n : ℕ} (hp : p.Prime) (hpn : p ∣ a (n + 1)) :
    ¬ p ∣ a (n + 2) := by
  intro hnext
  have hdiv : p ∣ Nat.gcd (a (n + 1)) (a (n + 2)) := Nat.dvd_gcd hpn hnext
  have hcop := coprime_consecutive n
  change Nat.gcd (a (n + 1)) (a (n + 2)) = 1 at hcop
  rw [hcop] at hdiv
  exact hp.not_dvd_one hdiv

end A231830Progress

#print axioms A231830Progress.a_pos
#print axioms A231830Progress.coprime_consecutive
#print axioms A231830Progress.prime_not_dvd_consecutive
