import A2Result
import A2Rickert

namespace SixSquare.A2

/-- The only hypotheses in addition to the original square conditions are the
two literature estimates stated explicitly in A2Rickert. -/
theorem up_to_twelve (F : FujitaEstimate) (R : RickertEstimate)
    {a b c : ℤ} (ha : 2≤a) (ha' : a≤12) (hab : a<b) (hbc : b<c) (H : Six a b c) :
    Three a b c :=
  up_to_twelve_of_ceilings (near_unit_ceiling F) (sqrt23_ceiling R) ha ha' hab hbc H

end SixSquare.A2
