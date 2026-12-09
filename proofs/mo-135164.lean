import OMAStatements.S_mo_135164
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.Pow

open Set Filter Real
open OMA.S_mo_135164

private def positiveSquare (x : ℝ) : ℝ := (max x 0) ^ 2

private lemma hasDerivAt_positiveSquare (x : ℝ) :
    HasDerivAt positiveSquare (2 * max x 0) x := by
  by_cases hx : x = 0
  · subst x
    apply hasDerivAt_of_hasDerivAt_of_ne (x := 0) (g := fun y : ℝ => 2 * max y 0)
    · intro y hy
      by_cases h : y < 0
      · have ev : ∀ᶠ z : ℝ in nhds y, max z 0 = 0 := by
          filter_upwards [Iio_mem_nhds h] with z hz
          exact max_eq_right hz.le
        simpa [positiveSquare, max_eq_right h.le] using
          (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq (f₁ := positiveSquare) <|
            ev.mono fun z hz => by simp [positiveSquare, hz]
      · have hypos : 0 < y := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hy)
        have ev : ∀ᶠ z : ℝ in nhds y, max z 0 = z := by
          filter_upwards [Ioi_mem_nhds hypos] with z hz
          exact max_eq_left hz.le
        simpa [positiveSquare, max_eq_left hypos.le] using
          ((hasDerivAt_id y).pow 2).congr_of_eventuallyEq (f₁ := positiveSquare) <|
            ev.mono fun z hz => by simp [positiveSquare, hz]
    · exact (continuous_id.max continuous_const).pow 2 |>.continuousAt
    · exact (continuous_const.mul (continuous_id.max continuous_const)).continuousAt
  · by_cases h : x < 0
    · have ev : ∀ᶠ z : ℝ in nhds x, max z 0 = 0 := by
        filter_upwards [Iio_mem_nhds h] with z hz
        exact max_eq_right hz.le
      simpa [positiveSquare, max_eq_right h.le] using
        (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (f₁ := positiveSquare) <|
          ev.mono fun z hz => by simp [positiveSquare, hz]
    · have hxpos : 0 < x := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hx)
      have ev : ∀ᶠ z : ℝ in nhds x, max z 0 = z := by
        filter_upwards [Ioi_mem_nhds hxpos] with z hz
        exact max_eq_left hz.le
      simpa [positiveSquare, max_eq_left hxpos.le] using
        ((hasDerivAt_id x).pow 2).congr_of_eventuallyEq (f₁ := positiveSquare) <|
          ev.mono fun z hz => by simp [positiveSquare, hz]

private theorem ode_order
    {x y vx vy : ℝ → ℝ} {T : ℝ}
    (hxy0 : x 0 = y 0)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (vx t) t)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (vy t) t)
    (hder : ∀ t ∈ Icc 0 T, 0 < x t - y t → vx t - vy t ≤ x t - y t) :
    ∀ t ∈ Icc 0 T, x t ≤ y t := by
  let d : ℝ → ℝ := fun t => x t - y t
  let F : ℝ → ℝ := fun t => positiveSquare (d t)
  let F' : ℝ → ℝ := fun t => 2 * max (d t) 0 * (vx t - vy t)
  have hFder : ∀ t ∈ Icc 0 T, HasDerivAt F (F' t) t := by
    intro t ht
    dsimp [F, F', d]
    have h := (hasDerivAt_positiveSquare (x t - y t)).comp t ((hx t ht).sub (hy t ht))
    exact h.congr_of_eventuallyEq (f₁ := fun s => positiveSquare (x s - y s)) <|
      Filter.Eventually.of_forall fun _ => rfl
  have hFcont : ContinuousOn F (Icc 0 T) := by
    intro t ht
    exact (hFder t ht).continuousAt.continuousWithinAt
  have hF0 : F 0 ≤ 0 := by simp [F, d, positiveSquare, hxy0]
  have hbound : ∀ t ∈ Ico 0 T, F' t ≤ 2 * F t + 0 := by
    intro t ht
    have ht' : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
    by_cases hd : 0 < d t
    · have hm : max (d t) 0 = d t := max_eq_left hd.le
      have hb := hder t ht' hd
      change vx t - vy t ≤ d t at hb
      have htwo : 0 ≤ 2 * d t := mul_nonneg (by norm_num) hd.le
      have hmul := mul_le_mul_of_nonneg_left hb htwo
      dsimp [F', F, positiveSquare]
      rw [hm]
      nlinarith
    · have hm : max (d t) 0 = 0 := max_eq_right (le_of_not_gt hd)
      simp [F', F, positiveSquare, hm]
  have hgr : ∀ t ∈ Icc 0 T, F t ≤ gronwallBound 0 2 0 (t - 0) :=
    le_gronwallBound_of_liminf_deriv_right_le hFcont
      (fun t ht r hr => (hFder t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt.liminf_right_slope_le hr)
      hF0 hbound
  intro t ht
  have hle : F t ≤ 0 := by simpa [gronwallBound_ε0_δ0] using hgr t ht
  have hnonneg : 0 ≤ F t := by simp [F, positiveSquare]
  have hzero : F t = 0 := le_antisymm hle hnonneg
  have hmax : max (d t) 0 = 0 := by simpa [F, positiveSquare] using hzero
  have hdt : d t ≤ 0 := max_eq_right_iff.mp hmax
  exact sub_nonpos.mp hdt

private lemma abs_mul_sin_le (e z : ℝ) : |e * Real.sin z| ≤ |e| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg e) (Real.abs_sin_le_one z)

private lemma lower_deriv_bound (a b e t xl xp : ℝ) (hxp : 0 < xl - xp) :
    ((a - |e|) + b * Real.sin t + Real.sin xl + 0 * Real.sin (2 * xl)) -
        (a + b * Real.sin t + Real.sin xp + e * Real.sin (2 * xp)) ≤ xl - xp := by
  have he := (abs_le.mp (abs_mul_sin_le e (2 * xp))).1
  have hs : Real.sin xl - Real.sin xp ≤ xl - xp := by
    calc
      Real.sin xl - Real.sin xp ≤ |Real.sin xl - Real.sin xp| := le_abs_self _
      _ ≤ |xl - xp| := Real.abs_sin_sub_sin_le xl xp
      _ = xl - xp := abs_of_pos hxp
  nlinarith

private lemma upper_deriv_bound (a b e t xp xu : ℝ) (hxp : 0 < xp - xu) :
    (a + b * Real.sin t + Real.sin xp + e * Real.sin (2 * xp)) -
        ((a + |e|) + b * Real.sin t + Real.sin xu + 0 * Real.sin (2 * xu)) ≤ xp - xu := by
  have he := (abs_le.mp (abs_mul_sin_le e (2 * xp))).2
  have hs : Real.sin xp - Real.sin xu ≤ xp - xu := by
    calc
      Real.sin xp - Real.sin xu ≤ |Real.sin xp - Real.sin xu| := le_abs_self _
      _ ≤ |xp - xu| := Real.abs_sin_sub_sin_le xp xu
      _ = xp - xu := abs_of_pos hxp
  nlinarith

theorem OMA.proof : type_of% @OMA.S_mo_135164.main := by
  intro a b e L P U hL hP hU
  have hLP : L ≤ P := by
    intro u
    rcases hL u with ⟨xl, hxl0, hxlT, hxl'⟩
    rcases hP u with ⟨xp, hxp0, hxpT, hxp'⟩
    have hpoint := ode_order (T := 2 * Real.pi)
      (x := xl) (y := xp)
      (vx := fun t => (a - |e|) + b * Real.sin t + Real.sin (xl t) + 0 * Real.sin (2 * xl t))
      (vy := fun t => a + b * Real.sin t + Real.sin (xp t) + e * Real.sin (2 * xp t))
      (hxl0.trans hxp0.symm) hxl' hxp'
      (fun t _ ht => lower_deriv_bound a b e t (xl t) (xp t) ht)
    have hend := hpoint (2 * Real.pi) ⟨by positivity, le_rfl⟩
    rw [hxlT, hxpT] at hend
    nlinarith [Real.pi_pos]
  have hPU : P ≤ U := by
    intro u
    rcases hP u with ⟨xp, hxp0, hxpT, hxp'⟩
    rcases hU u with ⟨xu, hxu0, hxuT, hxu'⟩
    have hpoint := ode_order (T := 2 * Real.pi)
      (x := xp) (y := xu)
      (vx := fun t => a + b * Real.sin t + Real.sin (xp t) + e * Real.sin (2 * xp t))
      (vy := fun t => (a + |e|) + b * Real.sin t + Real.sin (xu t) + 0 * Real.sin (2 * xu t))
      (hxp0.trans hxu0.symm) hxp' hxu'
      (fun t _ ht => upper_deriv_bound a b e t (xp t) (xu t) ht)
    have hend := hpoint (2 * Real.pi) ⟨by positivity, le_rfl⟩
    rw [hxpT, hxuT] at hend
    nlinarith [Real.pi_pos]
  exact ⟨CircleDeg1Lift.translationNumber_mono hLP,
    CircleDeg1Lift.translationNumber_mono hPU⟩

#print axioms OMA.proof
