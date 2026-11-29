import Density
namespace CubicResidueProgress

/-- With the split prime determined, the two consecutive integer intervals for the final
odd prime put the leading coefficient outside its permitted range. -/
theorem quadratic_gap {q r : ℤ} (large : 1344<q) (rlo : q^2≤2*r)
    (oq : Odd q) (orr : Odd r) :
    let G := (q+3)*r^2-(2*q-1)*q^2*r+(2*q-1)*q^2
    ¬(-16≤G ∧ G<0) := by
  dsimp
  let j := 2*q^2-7*q+20
  let f := fun t : ℤ => (q+3)*t^2-(2*q-1)*q^2*t+(2*q-1)*q^2
  intro range
  change -16≤f r ∧ f r<0 at range
  have diff (s : ℤ) : f r - f s=(r-s)*((q+3)*(r+s)-(2*q-1)*q^2) := by dsimp [f]; ring
  have first : 0<f j := by
    dsimp [f,j]
    nlinarith only [mul_nonneg (show 0≤q by omega) (show 0≤126*q-440 by omega)]
  have second : f (j-2)< -16 := by
    dsimp [f,j]
    nlinarith only [mul_nonneg (show 0≤q^2 by positivity) (show 0≤4*q-128 by omega),
      large]
  have b : 0≤(q+3)*(r+(j-2))-(2*q-1)*q^2 := by
    dsimp [j]
    have rr : 4≤r := by nlinarith
    nlinarith only [mul_nonneg (show 0≤q by omega) (show 0≤r-4 by omega),large,rr]
  have oj : Odd j := by
    obtain ⟨v,hv⟩ := oq
    refine ⟨q^2-7*v+6,?_⟩
    dsimp [j]
    omega
  have cases : j≤r ∨ r≤j-2 := by
    obtain ⟨v,hv⟩ := oj
    obtain ⟨w,hw⟩ := orr
    omega
  rcases cases with ge|le
  · have b' : 0≤(q+3)*(r+j)-(2*q-1)*q^2 := by nlinarith only [b,large]
    have z := mul_nonneg (show 0≤r-j by omega) b'
    linarith only [diff j,z,range.2,first]
  · have z := mul_nonpos_of_nonpos_of_nonneg (show r-(j-2)≤0 by omega) b
    linarith only [diff (j-2),z,range.1,second]

end CubicResidueProgress
#print axioms CubicResidueProgress.quadratic_gap
