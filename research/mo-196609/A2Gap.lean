import A2Band1
import A2Band2
import A2Band3
import A2Band4
import A2Band5
import A2Band6
import A2Band7
import A2Band8

namespace SixSquare.A2

theorem a2_root_gap {r s x y : ℤ} (hr : 5 ≤ r) (hl : 4*r^3 ≤ s) (hu : s ≤ r^19)
    (hx : Even x) (hy : Even y) (xp : x^2=(r^2+1)*s^2+r^2-3)
    (yp : y^2=(r^2-1)*s^2+5-r^2) : False := by
  by_cases h₁ : s ≤ 8*r^5
  · exact strip1 hr hl h₁ hx hy xp yp
  by_cases h₂ : s ≤ 32*r^5
  · exact strip2 hr (le_of_not_ge h₁) h₂ hx hy xp yp
  by_cases h₃ : s ≤ 10*r^9
  · exact strip3 hr (le_of_not_ge h₂) h₃ hx hy xp yp
  by_cases h₄ : s ≤ r^11
  · exact strip4 hr (le_of_not_ge h₃) h₄ hx hy xp yp
  by_cases h₅ : s ≤ r^13
  · exact strip5 hr (le_of_not_ge h₄) h₅ hx hy xp yp
  by_cases h₆ : s ≤ r^15
  · exact strip6 hr (le_of_not_ge h₅) h₆ hx hy xp yp
  by_cases h₇ : s ≤ r^17
  · exact strip7 hr (le_of_not_ge h₆) h₇ hx hy xp yp
  exact strip8 hr (le_of_not_ge h₇) hu hx hy xp yp


end SixSquare.A2
