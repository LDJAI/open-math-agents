import Mathlib

/-!
# The two-frequency case of MathOverflow 352596

This is the exact current LTS statement. It is only a two-frequency special
case of the original smooth Fourier-series question.
-/

namespace OMA.S_mo_352596

theorem main : ∀ a b : ℝ,
    (∀ x : ℝ, (a*Real.sin x+(b/2)*Real.sin (2*x)) *
      (a*Real.cos x+2*b*Real.cos (2*x)) =
      (a*Real.sin x+b*Real.sin (2*x)) *
      (a*Real.cos x+b*Real.cos (2*x))) ↔ a=0 ∨ b=0 := by
  intro a b
  constructor
  · intro h
    have hpi := h (Real.pi / 2)
    rw [Real.sin_pi_div_two, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring,
      Real.sin_pi, Real.cos_pi_div_two, Real.cos_pi] at hpi
    have hab : a * b = 0 := by
      nlinarith only [hpi]
    exact mul_eq_zero.mp hab
  · intro h x
    rcases h with rfl | rfl <;> ring

#print axioms main

end OMA.S_mo_352596
