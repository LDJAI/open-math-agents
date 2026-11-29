import Mathlib.Tactic

/-! Partial results for LeftToSolve mo-196609, Proposition 3 of MathOverflow 196609. -/
namespace SixSquare

def Six (a b c : ℤ) : Prop :=
  IsSquare (a*b-1) ∧ IsSquare (b*c-1) ∧ IsSquare (c*a-1) ∧
  IsSquare (a*b-a-b+c) ∧ IsSquare (b*c-b-c+a) ∧ IsSquare (c*a-c-a+b)

def Three (a b c : ℤ) : Prop :=
  IsSquare (a*b+a+b-c) ∧ IsSquare (b*c+b+c-a) ∧ IsSquare (c*a+c+a-b)

private theorem root {n : ℤ} (h : IsSquare n) : ∃ r : ℤ, 0 ≤ r ∧ r^2 = n := by
  obtain ⟨r, hr⟩ := h
  exact ⟨|r|, abs_nonneg _, by rw [sq_abs, pow_two, ← hr]⟩

theorem regular {a b c r : ℤ} (hr : r^2 = a*b-1) (hc : c = a+b+2*r) :
    Three a b c := by
  subst c
  refine ⟨⟨r-1, ?_⟩, ⟨b+r+1, ?_⟩, ⟨a+r+1, ?_⟩⟩ <;> nlinarith only [hr]

private theorem descent_signs {a b c r s t : ℤ} (ha : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hr : r^2 = a*b-1) (hs : s^2 = c*a-1) (ht : t^2 = b*c-1) :
    0 < a*t-r*s ∧ 0 < b*s-r*t := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  constructor
  ·
    have H : (r*s)^2 < (a*t)^2 := by
      rw [mul_pow, mul_pow, hr, hs, ht]
      nlinarith only [show 0 < a*(b+c-a)-1 by
        nlinarith only [mul_nonneg (by omega : 0 ≤ a-1) (by omega : 0 ≤ b+c-a-1), ha, hab, hbc]]
    have J := abs_lt_of_sq_lt_sq H (mul_nonneg ha0.le ht0)
    rw [abs_of_nonneg (mul_nonneg hr0 hs0)] at J
    exact sub_pos.mpr J
  ·
    have H : (r*t)^2 < (b*s)^2 := by
      rw [mul_pow, mul_pow, hr, hs, ht]
      nlinarith only [show 0 < b*(a+c-b)-1 by
        nlinarith only [mul_nonneg (by omega : 0 ≤ b-1) (by omega : 0 ≤ a+c-b-1), ha, hab, hbc]]
    have J := abs_lt_of_sq_lt_sq H (mul_nonneg hb0.le hs0)
    rw [abs_of_nonneg (mul_nonneg hr0 ht0)] at J
    exact sub_pos.mpr J

/-- A counterexample would already need an exceptionally large third member.
Only four of the six square assumptions enter this bound. -/
theorem regular_or_large {a b c : ℤ} (ha : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (h₁ : IsSquare (a*b-1)) (h₂ : IsSquare (b*c-1)) (h₃ : IsSquare (c*a-1))
    (h₄ : IsSquare (b*c-b-c+a)) :
    (∃ r : ℤ, r^2 = a*b-1 ∧ c = a+b+2*r) ∨ 64*b^3 < c := by
  obtain ⟨r, hr0, hr⟩ := root h₁
  obtain ⟨t, ht0, ht⟩ := root h₂
  obtain ⟨s, hs0, hs⟩ := root h₃
  obtain ⟨v, hv0, hv⟩ := root h₄
  let e := 2*a*b*c-a-b-c-2*r*s*t
  let f := a*t-r*s
  let g := b*s-r*t
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := by omega
  have hrp : 0 < r := by nlinarith [mul_nonneg (show 0 ≤ a-2 by omega) hb0.le]
  have hf2 : f^2 = a*e+1 := by
    dsimp [f,e]
    calc
      _ = a^2*t^2+r^2*s^2-2*a*t*r*s := by ring
      _ = _ := by rw [hr,hs,ht]; ring
  have hg2 : g^2 = b*e+1 := by
    dsimp [g,e]
    calc
      _ = b^2*s^2+r^2*t^2-2*b*s*r*t := by ring
      _ = _ := by rw [hr,hs,ht]; ring
  obtain ⟨hf',hg'⟩ := descent_signs ha hab hbc hr0 hs0 ht0 hr hs ht
  have hf : 0 < f := hf'
  have hg : 0 < g := hg'
  have he0 : 0 ≤ e := by
    by_contra! H
    nlinarith only [hf2, mul_le_mul_of_nonneg_left (show e ≤ -1 by omega) ha0.le,
      sq_nonneg f, ha]
  have htrep : t = b*f+r*g := by
    dsimp [f,g]
    linear_combination t*hr
  have hcform : c = a+b+(2*a*b-1)*e+2*r*f*g := by
    have E : (b*f+r*g)^2 = b^2*f^2+r^2*g^2+2*b*r*f*g := by ring
    rw [← htrep, ht, hf2, hg2, hr] at E
    apply mul_left_cancel₀ (a := b) (ne_of_gt hb0)
    nlinarith only [E]
  by_cases he : e = 0
  · left
    refine ⟨r,hr,?_⟩
    have F : f = 1 := by rw [he] at hf2; nlinarith only [hf2, hf]
    have G : g = 1 := by rw [he] at hg2; nlinarith only [hg2, hg]
    rw [he,F,G] at hcform
    linarith
  right
  have hepos : 0 < e := by omega
  let d := (b-1)*f+r*g
  have hd : d = t-f := by dsimp [d]; linarith only [htrep]
  have hdsq : d^2-v^2 = (a-1)*e := by
    have E : 2*t*f = 2*b*f^2+2*r*f*g := by rw [htrep]; ring
    rw [hf2] at E
    rw [hd]
    nlinarith only [E, hv, ht, hf2, hcform]
  have hb1 : 0 < b-1 := by omega
  have Dpos : 0 < d := by dsimp [d]; positivity
  have hvd : v ≤ d-1 := by
    have H : 0 < (a-1)*e := mul_pos (by omega) hepos
    by_contra! K
    have L : d ≤ v := by omega
    nlinarith only [mul_nonneg (sub_nonneg.mpr L) (show 0 ≤ v+d by omega), H, hdsq]
  have hgap : 2*d-1 ≤ (a-1)*e := by
    nlinarith only [hdsq, mul_nonneg (show 0 ≤ d-1-v by omega) (show 0 ≤ d-1+v by omega)]
  have hrg1 : 0 < r*g := mul_pos hrp hg
  have hbf : b-1 ≤ (b-1)*f := by
    nlinarith only [mul_nonneg (by omega : 0 ≤ b-1) (by omega : 0 ≤ f-1)]
  have Eab : b ≤ a*e := by dsimp [d] at hgap; nlinarith only [hgap, hbf, hrg1, hepos, hb0]
  have Hrg : (b-1)*f < r*g := by
    have H : ((b-1)*f)^2 < (r*g)^2 := by
      rw [mul_pow, mul_pow, hf2, hg2, hr]
      have B : b^2 ≤ a*b*e := by nlinarith only [mul_le_mul_of_nonneg_left Eab hb0.le]
      have C : 0 ≤ (a*b-a-b)*e := by
        apply mul_nonneg _ he0
        nlinarith only [mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ b-1 by omega), hab, ha]
      nlinarith only [B,C,mul_pos ha0 hb0,hb0]
    have K := abs_lt_of_sq_lt_sq H hrg1.le
    rw [abs_of_nonneg (mul_nonneg hb1.le hf.le)] at K
    exact K
  have Hgap : 4*(b-1)*f < (a-1)*e := by
    dsimp [d] at hgap
    nlinarith only [hgap, show (b-1)*f+1 ≤ r*g by omega]
  have Hsq := mul_self_lt_mul_self (show 0 ≤ 4*(b-1)*f by positivity) Hgap
  have Hbalance : 16*(b-1)^2*a < (a-1)^2*e := by
    apply (mul_lt_mul_iff_left₀ hepos).mp
    have K : (4*(b-1)*f)*(4*(b-1)*f) = 16*(b-1)^2*(a*e+1) := by rw [← hf2]; ring
    nlinarith only [Hsq,K,sq_nonneg (b-1)]
  have Pr : (a*b-1)*e < r*f*g := by
    have G : (r*e)^2 < (f*g)^2 := by
      rw [mul_pow, mul_pow, hr,hf2,hg2]
      nlinarith only [sq_nonneg e, mul_pos ha0 hepos, mul_pos hb0 hepos]
    have G' := abs_lt_of_sq_lt_sq G (mul_nonneg hf.le hg.le)
    rw [abs_of_nonneg (mul_nonneg hr0 he0)] at G'
    nlinarith only [mul_lt_mul_of_pos_left G' hrp, congrArg (fun k : ℤ => k*e) hr]
  have hcb : 4*(a*b-1)*e < c := by nlinarith only [hcform,Pr,ha0,hb0,hepos]
  have Hpoly : b^3*(a-1)^2 < (a*b-1)*(b-1)^2*a := by
    have I := mul_nonneg (show 0 ≤ b-a-1 by omega) (show 0 ≤ b*(2*a*b-a-b) by
      apply mul_nonneg hb0.le
      nlinarith only [mul_nonneg (by omega : 0 ≤ a-1) (by omega : 0 ≤ b-1), ha, hab])
    nlinarith only [I, mul_pos (show 0 < a-1 by omega) (sq_pos_of_pos hb0),
      mul_nonneg ha0.le (show 0 ≤ b-1 by omega), hb0]
  have X := mul_lt_mul_of_pos_left Hbalance (show 0 < 4*(a*b-1) by nlinarith only [hr, sq_nonneg r, hrp, sq_pos_of_pos hrp])
  have Y := mul_lt_mul_of_pos_right hcb (sq_pos_of_pos (by omega : 0 < a-1))
  by_contra! bad
  have Z := mul_le_mul_of_nonneg_right bad (sq_nonneg (a-1))
  nlinarith only [X,Y,Z,Hpoly]

theorem conclusion_below_cubic_bound {a b c : ℤ} (ha : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (H : Six a b c) (hc : c ≤ 64*b^3) : Three a b c := by
  obtain ⟨h₁,h₂,h₃,_,h₄,_⟩ := H
  rcases regular_or_large ha hab hbc h₁ h₂ h₃ h₄ with ⟨r,hr,hreg⟩ | hlarge
  · exact regular hr hreg
  · omega

/-- Two distinct square roots whose squares differ by K satisfy 2u ≤ K+1. -/
private theorem gap_upper {u v K : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hK : 0 < K) (h : u^2-v^2 = K) : 2*u ≤ K+1 := by
  have hlt : v < u := by
    by_contra! hh
    nlinarith only [h, hK, mul_nonneg (sub_nonneg.mpr hh) (add_nonneg hu hv)]
  nlinarith only [h, mul_nonneg (show 0 ≤ u-1-v by omega) (show 0 ≤ u-1+v by omega)]

/-- A square or a square successor as a coefficient yields an upper bound from
a difference of two integer squares. Both x and y may serve as the smaller member. -/
theorem upper_of_square_coefficient {x y c : ℤ} (hx : 3 ≤ x) (hy : 2 ≤ y)
    (hxy : IsSquare (x*y-x-y+c)) (hs : IsSquare (x*c-1))
    (hw : IsSquare ((x-1)*c+y-x)) (H : IsSquare x ∨ IsSquare (x-1)) :
    4*c < x^3*(y-1)^2 := by
  obtain ⟨u,hu,U⟩ := root hxy
  have hx0 : 0 < x := by omega
  have hx1 : 0 < x-1 := by omega
  have hy1 : 0 < y-1 := by omega
  have hU : c ≤ u^2 := by
    nlinarith only [U, mul_nonneg (show 0 ≤ x-2 by omega) (show 0 ≤ y-1 by omega), hy]
  have Hpos : 0 < x*(x-1)*(y-1) := mul_pos (mul_pos hx0 hx1) hy1
  rcases H with H | H
  · obtain ⟨k,hk,E⟩ := root H
    obtain ⟨s,hs0,S⟩ := root hs
    have D : (k*u)^2-s^2 = (x-1)*(x*(y-1)-1) := by rw [mul_pow,E,U,S]; ring
    have Dpos : 0 < (x-1)*(x*(y-1)-1) := by
      apply mul_pos hx1
      nlinarith only [mul_nonneg hx0.le (show 0 ≤ y-2 by omega), hx]
    have bound := gap_upper (mul_nonneg hk hu) hs0 Dpos D
    have L : 2*(k*u) ≤ x*(x-1)*(y-1) := by nlinarith only [bound,hx]
    have Q := mul_self_le_mul_self (by positivity : 0 ≤ 2*(k*u)) L
    have P : 2*(k*u)*(2*(k*u)) = 4*x*u^2 := by rw [← E]; ring
    have V : 4*c ≤ x*(x-1)^2*(y-1)^2 := by
      apply (mul_le_mul_iff_right₀ hx0).mp
      nlinarith only [mul_le_mul_of_nonneg_left hU hx0.le,P,Q]
    have gap := mul_pos (mul_pos hx0 (by omega : 0 < 2*x-1)) (sq_pos_of_pos hy1)
    nlinarith only [gap,V]
  · obtain ⟨k,hk,E⟩ := root H
    obtain ⟨w,hw0,W⟩ := root hw
    have D : (k*u)^2-w^2 = x*(x-2)*(y-1) := by rw [mul_pow,E,U,W]; ring
    have Dpos : 0 < x*(x-2)*(y-1) := mul_pos (mul_pos hx0 (by omega)) hy1
    have bound := gap_upper (mul_nonneg hk hu) hw0 Dpos D
    have L : 2*(k*u) ≤ x*(x-1)*(y-1) := by
      nlinarith only [bound, mul_pos hx0 hy1]
    have Q := mul_self_le_mul_self (by positivity : 0 ≤ 2*(k*u)) L
    have P : 2*(k*u)*(2*(k*u)) = 4*(x-1)*u^2 := by rw [← E]; ring
    have V : 4*c ≤ x^2*(x-1)*(y-1)^2 := by
      apply (mul_le_mul_iff_right₀ hx1).mp
      nlinarith only [mul_le_mul_of_nonneg_left hU hx1.le,P,Q]
    nlinarith only [V,mul_pos (sq_pos_of_pos hx0) (sq_pos_of_pos hy1)]

theorem conclusion_for_first_coefficient {a b c : ℤ} (ha : 3 ≤ a) (hab : a < b)
    (hbc : b < c) (H : Six a b c) (hclass : IsSquare a ∨ IsSquare (a-1))
    (hsep : a^3 ≤ 256*b) : Three a b c := by
  obtain ⟨_,_,hs,hu,_,hw⟩ := (show Six a b c from H)
  have Hall : Six a b c := by assumption
  have B := upper_of_square_coefficient ha (by omega : 2 ≤ b) hu
    (by convert hs using 1; ring : IsSquare (a*c-1))
    (by convert hw using 1; ring : IsSquare ((a-1)*c+b-a)) hclass
  apply conclusion_below_cubic_bound (by omega) hab hbc Hall
  have M := mul_le_mul_of_nonneg_right hsep (sq_nonneg (b-1))
  nlinarith only [B,M, mul_pos (show 0 < b by omega) (show 0 < 2*b-1 by omega)]

/-- In particular a = 5 and a = 10 work for every b and c. -/
theorem conclusion_for_five_or_ten {a b c : ℤ} (ha : a = 5 ∨ a = 10)
    (hab : a < b) (hbc : b < c) (H : Six a b c) : Three a b c := by
  rcases ha with rfl | rfl
  · exact conclusion_for_first_coefficient (by decide) hab hbc H (.inr ⟨2,by decide⟩) (by nlinarith)
  · exact conclusion_for_first_coefficient (by decide) hab hbc H (.inr ⟨3,by decide⟩) (by nlinarith)

theorem conclusion_for_second_coefficient {a b c : ℤ} (ha : 2 ≤ a) (ha' : a ≤ 17)
    (hab : a < b) (hbc : b < c) (H : Six a b c) (hclass : IsSquare b ∨ IsSquare (b-1)) :
    Three a b c := by
  obtain ⟨_,hs,_,hu,hw,_⟩ := (show Six a b c from H)
  have Hall : Six a b c := by assumption
  have B := upper_of_square_coefficient (by omega : 3 ≤ b) ha
    (by convert hu using 1; ring : IsSquare (b*a-b-a+c)) hs
    (by convert hw using 1; ring : IsSquare ((b-1)*c+a-b)) hclass
  apply conclusion_below_cubic_bound ha hab hbc Hall
  have hb0 : 0 < b := by omega
  have M := mul_le_mul_of_nonneg_right (show (a-1)^2 ≤ 256 by
    nlinarith only [mul_nonneg (show 0 ≤ 17-a by omega) (show 0 ≤ a+15 by omega)]) (show 0 ≤ b^3 by positivity)
  nlinarith only [B,M]

/-- A prime power divisor of c, with odd base, divides one of the two
positive integers t-s and t+s, where s²=ac-1 and t²=bc-1. -/
theorem prime_power_size {a b c p : ℤ} (k : ℕ) (hp : Prime p) (hp3 : 3 ≤ p)
    (hdiv : p^k ∣ c) (ha : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (h₂ : IsSquare (b*c-1)) (h₃ : IsSquare (c*a-1)) :
    (p^k)^2 < 4*b*c := by
  obtain ⟨s,hs0,hs⟩ := root h₃
  obtain ⟨t,ht0,ht⟩ := root h₂
  have hc : 0 < c := by omega
  have hb : 0 < b := by omega
  have hp0 : 0 < p := by omega
  have P : 0 < p^k := pow_pos hp0 k
  have hst : s < t := by
    have Q : s^2 < t^2 := by nlinarith only [hs,ht,mul_lt_mul_of_pos_right hab hc]
    simpa [abs_of_nonneg hs0] using abs_lt_of_sq_lt_sq Q ht0
  have DS : p^k ∣ (t-s)*(t+s) := by
    have E : (t-s)*(t+s) = c*(b-a) := by nlinarith only [ht,hs]
    rw [E]
    exact dvd_mul_of_dvd_left hdiv _
  have bound : p^k ≤ t+s := by
    by_cases K : k = 0
    · rw [K,pow_zero]; omega
    have pc : p ∣ c := (dvd_pow_self p K).trans hdiv
    have nt : ¬p ∣ t := by
      intro pt
      have a1 : p ∣ b*c-t*t := dvd_sub (dvd_mul_of_dvd_right pc b) (dvd_mul_of_dvd_left pt t)
      have a2 : b*c-t*t = 1 := by nlinarith only [ht]
      rw [a2] at a1
      exact (by have := Int.le_of_dvd (by decide : (0:ℤ) < 1) a1; omega : False)
    by_cases L : p ∣ t-s
    · have ns : ¬p ∣ t+s := by
        intro R
        have D := dvd_add L R
        have E : (t-s)+(t+s) = 2*t := by ring
        rw [E] at D
        rcases hp.dvd_or_dvd D with h | h
        · have := Int.le_of_dvd (by decide : (0:ℤ) < 2) h
          omega
        · exact nt h
      have hdiff := Int.le_of_dvd (sub_pos.mpr hst) (hp.pow_dvd_of_dvd_mul_right k ns DS)
      omega
    · exact Int.le_of_dvd (by omega) (hp.pow_dvd_of_dvd_mul_left k L DS)
  have Q := mul_self_le_mul_self P.le bound
  nlinarith only [Q, ht, mul_pos (by omega : 0 < t-s) (by omega : 0 < 3*t+s)]

/-- Covers, for example, every odd prime power c and twice any odd prime power.
The complementary factor m can be as large as 4b. -/
theorem conclusion_for_prime_power_factor {a b c p m : ℤ} (k : ℕ)
    (hp : Prime p) (hp3 : 3 ≤ p) (hc : c = p^k*m) (hm : 0 < m) (hm' : m ≤ 4*b)
    (ha : 2 ≤ a) (hab : a < b) (hbc : b < c) (H : Six a b c) : Three a b c := by
  have hg := prime_power_size k hp hp3 (show p^k ∣ c from ⟨m,hc⟩) ha hab hbc H.2.1 H.2.2.1
  have hcp : 0 < c := by omega
  have hb : 0 < b := by omega
  have K := mul_lt_mul_of_pos_right hg (sq_pos_of_pos hm)
  have E : c*c = (p^k)^2*m^2 := by rw [← mul_pow, ← hc, pow_two]
  have B : c < 4*b*m^2 := by
    apply (mul_lt_mul_iff_right₀ hcp).mp
    nlinarith only [K,E]
  have M := mul_self_le_mul_self hm.le hm'
  apply conclusion_below_cubic_bound ha hab hbc H
  nlinarith only [B,mul_le_mul_of_nonneg_left M hb.le]

/-- The binder order and all six premises are those of the accepted statement. -/
def Target : Prop :=
  ∀ a b c : ℤ, 2 ≤ a → a < b → b < c →
    IsSquare (a*b-1) → IsSquare (b*c-1) → IsSquare (c*a-1) →
    IsSquare (a*b-a-b+c) → IsSquare (b*c-b-c+a) → IsSquare (c*a-c-a+b) →
    IsSquare (a*b+a+b-c) ∧ IsSquare (b*c+b+c-a) ∧ IsSquare (c*a+c+a-b)

/-- Any six-square triple above the cubic bound would actually refute the
original statement: its first proposed square would be negative. -/
theorem target_iff_cubic_bound :
    Target ↔ ∀ a b c : ℤ, 2 ≤ a → a < b → b < c → Six a b c → c ≤ 64*b^3 := by
  constructor
  · intro T a b c ha hab hbc H
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := H
    obtain ⟨z, hz⟩ := (T a b c ha hab hbc h₁ h₂ h₃ h₄ h₅ h₆).1
    have hb : 1 ≤ b := by omega
    have hb2 : b ≤ b^2 := by nlinarith only [mul_nonneg (by omega : 0 ≤ b-1) (by omega : 0 ≤ b)]
    have hb3 : b^2 ≤ b^3 := by nlinarith only [mul_nonneg (by omega : 0 ≤ b-1) (sq_nonneg b)]
    nlinarith only [hz,sq_nonneg z, mul_nonneg (show 0 ≤ b-a by omega) (show 0 ≤ b by omega),
      hab,hb,hb2,hb3]
  · intro B a b c ha hab hbc h₁ h₂ h₃ h₄ h₅ h₆
    have H : Six a b c := ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    exact conclusion_below_cubic_bound ha hab hbc H (B a b c ha hab hbc H)

/-- One inverse Pell step reduces every c>b while preserving both pair-square
conditions. Reversing it gives the recurrence used by the integer search. -/
theorem pell_descent {a b c r s t : ℤ} (ha : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hr : r^2 = a*b-1) (hs : s^2 = c*a-1) (ht : t^2 = b*c-1) :
    let u := 2*a*b-1
    let s' := u*s-2*a*r*t
    let t' := u*t-2*b*r*s
    ∃ c' : ℤ, 0 < c' ∧ c' < c ∧ s'^2 = a*c'-1 ∧ t'^2 = b*c'-1 ∧
      s = u*s'+2*a*r*t' ∧ t = 2*b*r*s'+u*t' := by
  dsimp only
  let u := 2*a*b-1
  let sp := u*s-2*a*r*t
  let tp := u*t-2*b*r*s
  let cp := (u^2+4*a*b*r^2)*c-4*(a+b)*r^2-4*u*r*s*t
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hrp : 0 < r := by nlinarith only [hr,hr0,ha,hab,mul_nonneg (show 0 ≤ a-2 by omega) hb0.le]
  have unit : u^2-4*a*b*r^2 = 1 := by dsimp [u]; rw [hr]; ring
  have Sp : sp^2 = a*cp-1 := by
    have E : sp^2 = u^2*s^2+4*a^2*r^2*t^2-4*a*u*r*s*t := by dsimp [sp]; ring
    rw [hs,ht] at E
    dsimp [cp]
    nlinarith only [E,unit]
  have Tp : tp^2 = b*cp-1 := by
    have E : tp^2 = u^2*t^2+4*b^2*r^2*s^2-4*b*u*r*s*t := by dsimp [tp]; ring
    rw [hs,ht] at E
    dsimp [cp]
    nlinarith only [E,unit]
  have F := descent_signs ha hab hbc hr0 hs0 ht0 hr hs ht
  have hi : sp < s := by
    dsimp [sp,u]
    nlinarith only [mul_pos hrp F.1, congrArg (fun v : ℤ => v*s) hr]
  have lo : -s < sp := by
    dsimp [sp,u]
    nlinarith only [mul_pos ha0 F.2]
  refine ⟨cp, ?_, ?_, Sp, Tp, ?_, ?_⟩
  · by_contra! h
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos ha0.le h, Sp, sq_nonneg sp]
  · by_contra! h
    nlinarith only [mul_le_mul_of_nonneg_left h ha0.le,hs,Sp,
      mul_pos (sub_pos.mpr hi) (show 0 < s+sp by omega)]
  · change s = u*sp+2*a*r*tp
    dsimp [sp,tp]
    nlinarith only [congrArg (fun v : ℤ => v*s) unit]
  · change t = 2*b*r*sp+u*tp
    dsimp [sp,tp]
    nlinarith only [congrArg (fun v : ℤ => v*t) unit]

/-- When the difference of two squares is positive and even, their
nonnegative roots are at least two apart. -/
private theorem even_gap_upper {m v K : ℤ} (hm : 2 ≤ m) (hv : 0 ≤ v)
    (hK : 0 < K) (hE : Even K) (h : m^2-v^2 = K) : 4*m ≤ K+4 := by
  have L : v < m := by
    by_contra! h'
    nlinarith only [h,hK,mul_nonneg (show 0 ≤ v-m by omega) (show 0 ≤ v+m by omega)]
  have M : v ≤ m-2 := by
    by_contra! h'
    have E : v = m-1 := by omega
    rw [E] at h
    obtain ⟨j,hj⟩ := hE
    have : 2*(m-j) = 1 := by nlinarith only [hj,h]
    omega
  nlinarith only [h,mul_nonneg (show 0 ≤ m-2-v by omega) (show 0 ≤ m-2+v by omega)]

private theorem first_25_41 {c : ℤ} (hbc : 41 < c) (H : Six 25 41 c) :
    Three 25 41 c := by
  obtain ⟨u,hu,U⟩ := root H.2.2.2.1
  obtain ⟨s,hs,S⟩ := root H.2.2.1
  have hu' : 1 ≤ u := by by_contra! h; have := (show u=0 by omega); subst u; norm_num at U; omega
  have K : (5*u)^2-s^2 = 23976 := by nlinarith only [U,S]
  have J := even_gap_upper (by omega : 2 ≤ 5*u) hs (by decide : (0:ℤ)<23976)
    (by exact ⟨11988,by decide⟩) K
  apply conclusion_below_cubic_bound (by decide) (by decide) hbc H
  have L : u ≤ 1199 := by omega
  nlinarith only [U,mul_nonneg (show 0 ≤ 1199-u by omega) (show 0 ≤ 1199+u by omega)]

private theorem first_26_37 {c : ℤ} (hbc : 37 < c) (H : Six 26 37 c) :
    Three 26 37 c := by
  obtain ⟨u,hu,U⟩ := root H.2.2.2.1
  obtain ⟨w,hw,W⟩ := root H.2.2.2.2.2
  have hu' : 1 ≤ u := by by_contra! h; have := (show u=0 by omega); subst u; norm_num at U; omega
  have K : (5*u)^2-w^2 = 22464 := by nlinarith only [U,W]
  have J := even_gap_upper (by omega : 2 ≤ 5*u) hw (by decide : (0:ℤ)<22464)
    (by exact ⟨11232,by decide⟩) K
  apply conclusion_below_cubic_bound (by decide) (by decide) hbc H
  have L : u ≤ 1123 := by omega
  nlinarith only [U,mul_nonneg (show 0 ≤ 1123-u by omega) (show 0 ≤ 1123+u by omega)]

theorem conclusion_for_five_first_entries {a b c : ℤ}
    (ha : a=5 ∨ a=10 ∨ a=17 ∨ a=25 ∨ a=26)
    (hab : a<b) (hbc : b<c) (H : Six a b c) : Three a b c := by
  rcases ha with h | h | rfl | rfl | rfl
  · exact conclusion_for_five_or_ten (.inl h) hab hbc H
  · exact conclusion_for_five_or_ten (.inr h) hab hbc H
  · by_cases K : 17^3 ≤ 256*b
    · exact conclusion_for_first_coefficient (by decide) hab hbc H (.inr ⟨4,by decide⟩) K
    obtain ⟨r,hr,R⟩ := root H.1
    have L : r ≤ 17 := by
      by_contra! h
      have B : b ≤ 19 := by omega
      nlinarith only [R, B, mul_self_le_mul_self (by decide : (0:ℤ)≤18) (show 18 ≤ r by omega)]
    have B : b ≤ 19 := by omega
    interval_cases b <;> norm_num at R <;> nlinarith only [R, mul_nonneg (show 0 ≤ 17-r by omega) (show 0 ≤ 17+r by omega)]
  · by_cases K : 25^3 ≤ 256*b
    · exact conclusion_for_first_coefficient (by decide) hab hbc H (.inl ⟨5,by decide⟩) K
    obtain ⟨r,hr,R⟩ := root H.1
    have L : r ≤ 39 := by
      by_contra! h
      have B : b ≤ 61 := by omega
      nlinarith only [R,B,mul_self_le_mul_self (by decide : (0:ℤ)≤40) (show 40 ≤ r by omega)]
    have Lo : 25 ≤ r := by
      by_contra! h
      nlinarith only [R,hab,mul_self_le_mul_self hr (show r ≤ 24 by omega)]
    have B : b = 41 := by interval_cases r <;> norm_num at R <;> omega
    subst b
    exact first_25_41 hbc H
  · by_cases K : 26^3 ≤ 256*b
    · exact conclusion_for_first_coefficient (by decide) hab hbc H (.inr ⟨5,by decide⟩) K
    obtain ⟨r,hr,R⟩ := root H.1
    have L : r ≤ 42 := by
      by_contra! h
      have B : b ≤ 68 := by omega
      nlinarith only [R,B,mul_self_le_mul_self (by decide : (0:ℤ)≤43) (show 43 ≤ r by omega)]
    have Lo : 26 ≤ r := by
      by_contra! h
      nlinarith only [R,hab,mul_self_le_mul_self hr (show r ≤ 25 by omega)]
    have B : b = 37 := by interval_cases r <;> norm_num at R <;> omega
    subst b
    exact first_26_37 hbc H

end SixSquare
