import SixSquare

/-! Exact polynomial exclusion for the large-parameter part of a = 2.
The integer argument in this file uses no simultaneous approximation theorem. -/
namespace SixSquare.A2

def horner (r : ℤ) (p : List ℤ) (v : ℤ := 0) : ℤ :=
  p.foldl (fun h a => h*r+a) v

def certificate (lo h : ℤ) : List ℤ → Bool
  | [] => decide (0 < h)
  | a::p => decide (0 ≤ h) && certificate lo (h*lo+a) p

theorem horner_valid (p : List ℤ) {lo r h v : ℤ} (hl : 0 ≤ lo) (hr : lo ≤ r)
    (hv : h ≤ v) (hc : certificate lo h p = true) : 0 < horner r p v := by
  induction p generalizing h v with
  | nil => have H : 0 < h := by simpa [certificate] using hc
           exact lt_of_lt_of_le H hv
  | cons a p ih =>
    simp only [certificate, Bool.and_eq_true, decide_eq_true_eq] at hc
    apply ih _ hc.2
    exact add_le_add (mul_le_mul hv hr hl (hc.1.trans hv)) le_rfl

theorem cert_pos (p : List ℤ) {r : ℤ} (hr : 5 ≤ r)
    (hc : certificate 5 0 p = true) : 0 < horner r p := horner_valid p (by decide) hr le_rfl hc

theorem bern4 {l u s f c₀ c₁ c₂ c₃ c₄ : ℤ}
    (h : l < u) (hl : l ≤ s) (hu : s ≤ u) (h₀ : 0 < c₀) (h₁ : 0 < c₁)
    (h₂ : 0 < c₂) (h₃ : 0 < c₃) (h₄ : 0 < c₄)
    (id : (u-l)^4*f = c₀*(u-s)^4 + c₁*(s-l)*(u-s)^3 + c₂*(s-l)^2*(u-s)^2 +
      c₃*(s-l)^3*(u-s) + c₄*(s-l)^4) : 0 < f := by
  have A : 0 ≤ u-s := by omega
  have B : 0 ≤ s-l := by omega
  have J : 0 < (u-l)^4*f := by
    rw [id]
    rcases eq_or_lt_of_le hu with h' | h'
    · have : 0 < s-l := by omega
      positivity
    · have : 0 < u-s := by omega
      positivity
  exact (mul_pos_iff_of_pos_left (pow_pos (sub_pos.mpr h) 4)).mp J

def norm4 (a b k x2 y2 : ℤ) : ℤ :=
  (k^2-a^2*x2-b^2*y2)^2-4*a^2*b^2*x2*y2

theorem signed_zero {A B K x y : ℤ} (hx : Even x) (hy : Even y) (hk : Even K)
    (hn : norm4 A B (K-2) (x^2) (y^2) * norm4 A B (K+2) (x^2) (y^2) < 0) :
    norm4 A B K (x^2) (y^2) = 0 := by
  have gap (v : ℤ) (hv : Even v) (h : v ≠ 0) : 0 ≤ v^2-4 := by
    obtain ⟨j,hj⟩ := hv
    have V : v ≤ -2 ∨ 2 ≤ v := by omega
    rcases V with hh|hh
    · nlinarith only [mul_nonneg (show 0 ≤ -v-2 by omega) (show 0 ≤ -v+2 by omega)]
    · nlinarith only [mul_nonneg (show 0 ≤ v-2 by omega) (show 0 ≤ v+2 by omega)]
  have ex : Even (A*x) := hx.mul_left A
  have ey : Even (B*y) := hy.mul_left B
  by_contra H
  have Z : (K+A*x+B*y)*(K+A*x-B*y)*(K-A*x+B*y)*(K-A*x-B*y) ≠ 0 := by
    convert H using 1; unfold norm4; ring
  simp only [mul_ne_zero_iff] at Z
  have P := mul_nonneg (mul_nonneg (mul_nonneg (gap _ ((hk.add ex).add ey) Z.1.1.1)
    (gap _ ((hk.add ex).sub ey) Z.1.1.2)) (gap _ ((hk.sub ex).add ey) Z.1.2))
    (gap _ ((hk.sub ex).sub ey) Z.2)
  exact hn.not_ge (by convert P using 1; unfold norm4; ring)

def obst (r A B C D E F : ℤ) : ℤ :=
  (r^2-5)*(C*E-B*F)^2+(r^2-3)*(A*F-C*D)^2-2*(r^4-4*r^2-1)*(A*E-B*D)^2

theorem incompatible {r s x y A B C D E F : ℤ} (hs : s ≠ 0)
    (Q : (r^2-5)*x^2+(r^2-3)*y^2 = 2*(r^4-4*r^2-1)*s^2)
    (H : A*x+B*y=C*s) (J : D*x+E*y=F*s) (K : obst r A B C D E F ≠ 0) : False := by
  have X : (A*E-B*D)*x=(C*E-B*F)*s := by linear_combination E*H - B*J
  have Y : (A*E-B*D)*y=(A*F-C*D)*s := by linear_combination A*J - D*H
  have W : obst r A B C D E F * s^2 = 0 := by
    unfold obst
    linear_combination (A*E-B*D)^2*Q -
      (r^2-5)*((A*E-B*D)*x+(C*E-B*F)*s)*X -
      (r^2-3)*((A*E-B*D)*y+(A*F-C*D)*s)*Y
  exact (mul_ne_zero K (pow_ne_zero _ hs)) W

theorem signs {A B K x y : ℤ} (h : norm4 A B K (x^2) (y^2) = 0) :
    A*x+B*y=K ∨ A*x-B*y=K ∨ -A*x+B*y=K ∨ -A*x-B*y=K := by
  have Z : (A*x+B*y-K)*(A*x-B*y-K)*(-A*x+B*y-K)*(-A*x-B*y-K) = 0 := by
    convert h using 1; unfold norm4; ring
  rcases mul_eq_zero.mp Z with z|z
  · rcases mul_eq_zero.mp z with z|z
    · rcases mul_eq_zero.mp z with z|z
      · left; linarith
      · right; left; linarith
    · right; right; left; linarith
  · right; right; right; linarith

theorem strip_logic {r s x y A B C D E F : ℤ}
    (hs : s ≠ 0) (xp : x^2=(r^2+1)*s^2+r^2-3) (yp : y^2=(r^2-1)*s^2+5-r^2)
    (p : norm4 A B (C*s) (x^2) (y^2) = 0) (q : norm4 D E (F*s) (x^2) (y^2) = 0)
    (o₁ : obst r A B C D E F ≠ 0) (o₂ : obst r A B C D (-E) F ≠ 0)
    (o₃ : obst r A B C (-D) E F ≠ 0) (o₄ : obst r A B C (-D) (-E) F ≠ 0) : False := by
  have exist : ∃ i j : ℤ, i^2=x^2 ∧ j^2=y^2 ∧ A*i+B*j=C*s := by
    rcases signs p with h|h|h|h
    · exact ⟨x,y,rfl,rfl,h⟩
    · exact ⟨x,-y,rfl,by ring,by linarith⟩
    · exact ⟨-x,y,by ring,rfl,by linarith⟩
    · exact ⟨-x,-y,by ring,by ring,by linarith⟩
  obtain ⟨i,j,I,J,L⟩ := exist
  have Q : (r^2-5)*i^2+(r^2-3)*j^2=2*(r^4-4*r^2-1)*s^2 := by
    rw [I,J,xp,yp]; ring
  rw [← I,← J] at q
  rcases signs q with k|k|k|k
  · exact incompatible hs Q L k o₁
  · exact incompatible hs Q L (by nlinarith only [k]) o₂
  · exact incompatible hs Q L k o₃
  · exact incompatible hs Q L (by nlinarith only [k]) o₄

end SixSquare.A2
