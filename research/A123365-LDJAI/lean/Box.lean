import Density
namespace CubicResidueProgress

private theorem abs_factor_bound {x y n : ℤ} (hy : y≠0) (eq : x*y=n) : |x|≤|n| := by
  rw [←eq,abs_mul]
  have m := mul_le_mul_of_nonneg_left (Int.one_le_abs hy) (abs_nonneg x)
  simpa using m

private theorem component_bound {k x m : ℤ} (hk : k≠0) (hx : 0≤x) :
    x ≤ |k*x+m| + |m| := by
  have mul := mul_le_mul_of_nonneg_right (Int.one_le_abs hk) hx
  have tri := abs_sub (k*x+m) m
  simpa [abs_mul,abs_of_nonneg hx] using
    (show 1*x ≤ |k*x+m| + |m| from mul.trans (by simpa [abs_mul,abs_of_nonneg hx] using tri))

/-- Bounding both variables in a nondegenerate integral bilinear equation by factoring. -/
theorem bilinear_box {U V L M T J X Y Z : ℕ} (hZ : 1≤Z) (hne : U≠V)
    (hx : U*X+M≠V*X) (hy : U*Y+L≠V*Y)
    (eq : U*(X*Y)+L*X+M*Y+T=V*(X*Y)+J)
    (hu : U≤8*Z) (hv : V≤8*Z) (hl : L≤4*Z) (hm : M≤4*Z)
    (ht : T≤8*Z) (hj : J≤8*Z) : X≤84*Z^2 ∧ Y≤84*Z^2 := by
  zify at *
  let k : ℤ := U-V
  let h : ℤ := T-J
  have k0 : k≠0 := by dsimp [k]; omega
  have fx : k*X+M≠0 := by dsimp [k]; intro e; apply hx; linarith only [e]
  have fy : k*Y+L≠0 := by dsimp [k]; intro e; apply hy; linarith only [e]
  have normk : |k|≤8*Z := by rw [abs_le]; dsimp [k]; omega
  have normh : |h|≤8*Z := by rw [abs_le]; dsimp [h]; omega
  have scaled := congrArg (fun t : ℤ => k*t) eq
  have formula : (k*X+M)*(k*Y+L)=L*M-k*h := by dsimp [k,h] at *; nlinarith only [scaled]
  have W : |(L:ℤ)*M-k*h|≤80*(Z:ℤ)^2 := by
    have tri := abs_sub ((L:ℤ)*M) (k*h)
    rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg L),abs_of_nonneg (Int.natCast_nonneg M)] at tri
    have s := mul_le_mul hl hm (Int.natCast_nonneg M) (by positivity)
    have t := mul_le_mul normk normh (abs_nonneg h) (by positivity)
    nlinarith only [tri,s,t]
  have bx := (abs_factor_bound fy formula).trans W
  rw [mul_comm (k*X+M) (k*Y+L)] at formula
  have by' := (abs_factor_bound fx formula).trans W
  have xx := component_bound (m:=(M:ℤ)) k0 (Int.natCast_nonneg X)
  have yy := component_bound (m:=(L:ℤ)) k0 (Int.natCast_nonneg Y)
  rw [abs_of_nonneg (Int.natCast_nonneg M)] at xx
  rw [abs_of_nonneg (Int.natCast_nonneg L)] at yy
  have zsq := mul_le_mul_of_nonneg_right hZ (Int.natCast_nonneg Z)
  constructor <;> nlinarith only [xx, yy, bx, by', hl, hm, zsq]

end CubicResidueProgress
#print axioms CubicResidueProgress.bilinear_box
