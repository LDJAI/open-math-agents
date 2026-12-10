import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace SpatialPascal
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
abbrev Ray := ℝ × ℝ
private def det (r s : Ray) : ℝ := r.2*s.1-r.1*s.2
noncomputable def patch (A B C D : E →ₗ[ℝ] ℝ) (s t : Ray) : E →ₗ[ℝ] ℝ :=
  (s.1*t.1) • A + (s.1*t.2) • B + (s.2*t.1) • C + (s.2*t.2) • D

/-- Six hyperplanes in cyclic order in a bilinear family. The two inequalities
say that two of the row parameters and two of the column parameters are
projectively distinct. The witness says that the first and fourth hyperplanes
are distinct. The conclusion contains every point of each opposite intersection. -/
theorem opposite_hyperplanes (A B C D : E →ₗ[ℝ] ℝ) (r v w x y z : Ray)
    (hr : v.2*r.1-v.1*r.2 ≠ 0) (hx : x.2*z.1-x.1*z.2 ≠ 0)
    (hp : ∃ U, patch A B C D r x U = 0 ∧ patch A B C D w y U ≠ 0) :
    ∃ H : E →ₗ[ℝ] ℝ, H ≠ 0 ∧ ∀ U,
      ((patch A B C D r x U = 0 ∧ patch A B C D w y U = 0) ∨
       (patch A B C D v x U = 0 ∧ patch A B C D w z U = 0) ∨
       (patch A B C D v y U = 0 ∧ patch A B C D r z U = 0)) → H U = 0 := by
  let p := patch A B C D
  let H := (-det v w * det y z) • p r x + (det v r * det x z) • p w y
  have h₁ (U : E) : H U = -det v w * det y z * p r x U +
      det v r * det x z * p w y U := by simp [H]
  have h₂ (U : E) : H U = det w r * det y z * p v x U +
      det v r * det x y * p w z U := by
    rw [h₁]; simp [p, patch, det]; ring
  have h₃ (U : E) : H U = det w r * det x z * p v y U +
      det v w * det x y * p r z U := by
    rw [h₁]; simp [p, patch, det]; ring
  refine ⟨H, ?_, ?_⟩
  · obtain ⟨U, h, k⟩ := hp
    have nz : H U ≠ 0 := by
      rw [h₁, show p r x U = 0 from h, mul_zero, zero_add]
      exact mul_ne_zero (mul_ne_zero hr hx) k
    intro he
    exact nz (by simp [he])
  · intro U hs
    rcases hs with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
    · simp only [h₁, show p r x U = 0 from h, show p w y U = 0 from k, mul_zero, add_zero]
    · simp only [h₂, show p v x U = 0 from h, show p w z U = 0 from k, mul_zero, add_zero]
    · simp only [h₃, show p v y U = 0 from h, show p r z U = 0 from k, mul_zero, add_zero]
end SpatialPascal
