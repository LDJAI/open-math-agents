import Mathlib.Topology.Homotopy.LocallyContractible

open Set ContinuousMap

namespace Mo455130

/-- The standard Hilbert cube with the product topology. -/
abbrev HilbertCube := ℕ → Set.Icc (0 : ℝ) 1

/-- The pseudo-boundary: points with at least one endpoint coordinate. -/
abbrev PseudoBoundary :=
  {x : HilbertCube // ∃ n : ℕ, (x n : ℝ) = 0 ∨ (x n : ℝ) = 1}

/-- MathOverflow 455130: the pseudo-boundary of the Hilbert cube is contractible and
locally contractible. -/
theorem main :
    ContractibleSpace PseudoBoundary ∧ LocallyContractibleSpace PseudoBoundary := by
  sorry

end Mo455130
