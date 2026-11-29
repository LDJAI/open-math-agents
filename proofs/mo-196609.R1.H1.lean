import OMAReductions.R_mo_196609_R1
import Mathlib.Tactic

-- Credit: @LDJAI
namespace CubicGap
private theorem root {n : ℤ} (h : IsSquare n) : ∃ r : ℤ, 0 ≤ r ∧ r^2 = n := by
  obtain ⟨r, hr⟩ := h
  exact ⟨|r|, abs_nonneg _, by rw [sq_abs, pow_two, ← hr]⟩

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


end CubicGap

theorem OMA.solution : OMA.R_mo_196609_R1.H1 := by
  intro a b c ha hab hbc h1 h2 h3 h4
  exact CubicGap.regular_or_large ha hab hbc h1 h2 h3 h4
