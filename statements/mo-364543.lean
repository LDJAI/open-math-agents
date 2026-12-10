import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic

/-!
# Can a generic rope exert the same force as a rope with loops?

Felipe Hernández, MathOverflow 364543, June 30, 2020.
https://mathoverflow.net/questions/364543
This formalizes the author's preferred Question′ about an explicit dense class at
each vertex count, with the ordinary product topology on positions. Competitors
have arbitrary length. Geometry and point-load definitions follow PRabahy's
statement proposal in lefttosolve2/open-math-agents PR 163526. Credit: LDJAI.
-/

namespace OMA.S_mo_364543

/-- Points of `ℝ³`. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A rope: a sequence of points in which consecutive points are distinct. -/
def IsRope (γ : List E) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < γ.length), γ[i] ≠ γ[i + 1]

/-- The unit direction `(b - a) / |b - a|` of the segment from `a` to `b`. -/
noncomputable def direction (a b : E) : E :=
  ‖b - a‖⁻¹ • (b - a)

open Classical in
/-- The force `F_γ = ∑_j τ_j (δ_{x_{j+1}} - δ_{x_j})`, recorded as the vector mass it puts on each
point `z`. -/
noncomputable def force (γ : List E) (z : E) : E :=
  ((γ.zip γ.tail).map fun p =>
    ((if z = p.2 then (1 : ℝ) else 0) - (if z = p.1 then 1 else 0)) • direction p.1 p.2).sum

/-- `γ` is generic: its points are all distinct, no three are collinear and no four coplanar. -/
def IsGeneric (γ : List E) : Prop :=
  γ.Nodup ∧
  (∀ a ∈ γ, ∀ b ∈ γ, ∀ c ∈ γ, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ ({a, b, c} : Set E)) ∧
  (∀ a ∈ γ, ∀ b ∈ γ, ∀ c ∈ γ, ∀ d ∈ γ, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ¬ Coplanar ℝ ({a, b, c, d} : Set E))

/-- `S(γ)` has no loops: consecutive segments meet only at their shared point, and
non-consecutive segments are disjoint. -/
def NoSelfIntersection (γ : List E) : Prop :=
  (∀ (i : ℕ) (h : i + 2 < γ.length),
    segment ℝ γ[i] γ[i + 1] ∩ segment ℝ γ[i + 1] γ[i + 2] = {γ[i + 1]}) ∧
  (∀ (i j : ℕ) (hi : i + 1 < γ.length) (hj : j + 1 < γ.length), i + 2 ≤ j →
    Disjoint (segment ℝ γ[i] γ[i + 1]) (segment ℝ γ[j] γ[j + 1]))

/-- A dense class of original ropes admits no self-intersecting force-equivalent competitor. -/
theorem main : ∀ n : ℕ, ∃ S : Set (Fin n → E), Dense S ∧
    ∀ x ∈ S, IsRope (List.ofFn x) ∧ ∀ η : List E, IsRope η →
      force (List.ofFn x) = force η → NoSelfIntersection η := by
  sorry

end OMA.S_mo_364543
