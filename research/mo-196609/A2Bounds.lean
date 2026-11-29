import Mathlib.Tactic

namespace SixSquare.A2

/-- Integer consequence of the simultaneous approximation bound for √(1±1/N). -/
def NearUnitCeiling : Prop :=
  ∀ (r s x y : ℤ) (d : ℕ), 7 ≤ r → 0 < s → 0 ≤ x → 0 ≤ y →
    x^2=(r^2+1)*s^2+r^2-3 → y^2=(r^2-1)*s^2+5-r^2 →
    d < 100 → (22*r^2)^100 * (5:ℤ)^d < (4*(r^2)^2)^d →
    (r*s)^(100-d) < (362*(r^2)^2)^100

/-- Integer consequence of Rickert's simultaneous √2, √3 bound. -/
def Sqrt23Ceiling : Prop :=
  ∀ u s v : ℤ, 0 < u → 0 ≤ s → 0 ≤ v → s^2=2*u^2-23 →
    v^2=12*u^2-143 → s≤10^115

end SixSquare.A2
