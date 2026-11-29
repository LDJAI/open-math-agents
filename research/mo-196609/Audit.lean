import FixedFirst

/-! Definitional comparison with the proposition from LeftToSolve's
statements/mo-196609.lean, Git blob cdfff18854fe437f71e1cbbafb7b0a75572b5c6f.
Only the proposition is transcribed. No upstream proof is imported. -/
example : SixSquare.Target =
  (∀ a b c : ℤ, 2 ≤ a → a < b → b < c →
    IsSquare (a * b - 1) → IsSquare (b * c - 1) → IsSquare (c * a - 1) →
    IsSquare (a * b - a - b + c) → IsSquare (b * c - b - c + a) → IsSquare (c * a - c - a + b) →
    IsSquare (a * b + a + b - c) ∧ IsSquare (b * c + b + c - a) ∧ IsSquare (c * a + c + a - b)) := rfl

#print axioms SixSquare.regular_or_large
#print axioms SixSquare.conclusion_below_cubic_bound
#print axioms SixSquare.target_iff_cubic_bound
#print axioms SixSquare.conclusion_for_first_coefficient
#print axioms SixSquare.conclusion_for_second_coefficient
#print axioms SixSquare.conclusion_for_five_first_entries
#print axioms SixSquare.conclusion_for_prime_power_factor
#print axioms SixSquare.pell_descent

#print axioms SixSquare.A2.a2_root_gap
#print axioms SixSquare.A2.two_below_nineteenth_power
#print axioms SixSquare.A2.near_unit_ceiling
#print axioms SixSquare.A2.sqrt23_ceiling
#print SixSquare.A2.up_to_twelve
#print axioms SixSquare.A2.up_to_twelve

#print axioms SixSquare.Window.root_window
#print axioms SixSquare.Window.finite_box_of_fourth_bound
#print axioms SixSquare.Window.fourth_bound
#print SixSquare.Window.fixed_first_finite
#print axioms SixSquare.Window.fixed_first_finite
