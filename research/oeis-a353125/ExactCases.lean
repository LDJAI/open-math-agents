import Reduction
namespace OMA.S_oeis_a353125
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
theorem attained {m n : ℕ} (h : m ∈ exceptions)
    (hc : (parts m 2 m).length ≤ (prev n).count m) :
    M m = (A000607 m : ℕ∞) := by
  exact le_antisymm (exceptional h).1
    ((Nat.cast_le.mpr ((enum_cap m).trans hc)).trans (prefix_bound m n))

theorem six : M 6 = (A000607 6 : ℕ∞) :=
  attained (n:=14) (by decide) (by decide +kernel)
theorem nine : M 9 = (A000607 9 : ℕ∞) :=
  attained (n:=28) (by decide) (by decide +kernel)
#print axioms six
#print axioms nine
theorem fifteen : M 15 = (A000607 15 : ℕ∞) :=
  attained (n:=817) (by decide) (by decide +kernel)
#print axioms fifteen
end OMA.S_oeis_a353125
