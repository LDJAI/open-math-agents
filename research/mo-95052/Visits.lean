import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Growth from visits to a good set

The variables are under the single-lineage probability law. `V` counts visits,
`G` counts successful trials, and `W` is the product of the local multipliers.
The variable `X` can be the sum of the conditional success probabilities minus
the number of successes. Only a one-sided comparison of this sum to the visit
count is required, together with the mean-square estimate proved below.
-/

namespace RandomChords
open MeasureTheory Set Finset Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The usual second moment bound for sums of orthogonal martingale differences.
It suffices that every increment is orthogonal to the preceding partial sum. -/
theorem increment_second_moment (S D : ℕ → Ω → ℝ)
    (h0 : ∀ᵐ x ∂μ, S 0 x = 0)
    (hadd : ∀ j, ∀ᵐ x ∂μ, S (j+1) x = S j x + D j x)
    (hS : ∀ j, Integrable (fun x => (S j x)^2) μ)
    (hD : ∀ j, Integrable (fun x => (D j x)^2) μ)
    (hSD : ∀ j, Integrable (fun x => S j x * D j x) μ)
    (hortho : ∀ j, (∫ x, S j x * D j x ∂μ) = 0)
    (hvar : ∀ j, (∫ x, (D j x)^2 ∂μ) ≤ 1) (n : ℕ) :
    (∫ x, (S n x)^2 ∂μ) ≤ n := by
  induction n with
  | zero =>
    have he : (fun x => (S 0 x)^2) =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [h0] with x hx
      simp [hx]
    rw [integral_congr_ae he]
    simp
  | succ j ih =>
    have he : (fun x => (S (j+1) x)^2) =ᵐ[μ]
        fun x => (S j x)^2 + 2 * (S j x * D j x) + (D j x)^2 := by
      filter_upwards [hadd j] with x hx
      rw [hx]
      ring
    have hpart : Integrable (fun x => (S j x)^2 + 2 * (S j x * D j x)) μ :=
      (hS j).add ((hSD j).const_mul 2)
    rw [integral_congr_ae he, integral_add hpart (hD j),
      integral_add (hS j) ((hSD j).const_mul 2), integral_const_mul, hortho]
    push_cast
    linarith [hvar j]

variable [IsProbabilityMeasure μ]

private theorem large_deficit {n p d : ℝ} (hn : 0 < n) (hp : 0 < p)
    (hd : p * n / 4 ≤ d) : 1 ≤ 16 * d^2 / (p*n)^2 := by
  rw [le_div_iff₀ (by positivity)]
  have h := sq_le_sq' (a := p*n/4) (b := d) (by linarith [mul_pos hp hn]) hd
  linarith

/-- A failure to realize the predicted number of gains has probability at
most 16/(p² n), with no independence assumption on trial outcomes. -/
theorem rare_gain_deficit {n p : ℝ} (hn : 0 < n) (hp : 0 < p)
    (V X : Ω → ℝ) (G : Ω → ℕ)
    (hX : Integrable (fun x => (X x)^2) μ)
    (hvar : (∫ x, (X x)^2 ∂μ) ≤ n)
    (hpred : ∀ᵐ x ∂μ, p * V x - G x ≤ X x)
    (hm : MeasurableSet {x | (G x : ℝ) < p * V x - p*n/4}) :
    μ.real {x | (G x : ℝ) < p * V x - p*n/4} ≤ 16 / (p^2 * n) := by
  let s := {x | (G x : ℝ) < p * V x - p*n/4}
  have hi : Integrable (s.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hm
  rw [← integral_indicator_one hm]
  apply (integral_mono_ae hi ((hX.const_mul 16).div_const ((p*n)^2)) ?_).trans
  · rw [integral_div, integral_const_mul]
    calc
      _ ≤ 16 * n / (p * n)^2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = _ := by field_simp
  · filter_upwards [hpred] with x hx
    by_cases hs : x ∈ s
    · rw [indicator_of_mem hs]
      change (G x : ℝ) < p * V x - p*n/4 at hs
      exact large_deficit hn hp (by linarith)
    · rw [indicator_of_notMem hs]
      positivity

private theorem visit_lower_pointwise {n p v d t w : ℝ} {g : ℕ}
    (hn : 0 < n) (hp : 0 < p) (hv : v ≤ n) (hd : p*v - g ≤ d)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hw : (3/2 : ℝ)^g ≤ w) :
    (t - 2 * (n-v) / n - 16 * d^2 / (p*n)^2) * (3/2 : ℝ)^⌊p*n/4⌋₊ ≤ t * w := by
  have hx : 0 ≤ 16 * d^2 / (p*n)^2 := by positivity
  have hy : 0 ≤ 2 * (n-v) / n := div_nonneg (by linarith) hn.le
  by_cases hg : p*n/4 ≤ g
  · have he : ⌊p*n/4⌋₊ ≤ g := by simpa using Nat.floor_mono hg
    exact mul_le_mul (by linarith) ((pow_le_pow_right₀ (by norm_num) he).trans hw)
      (by positivity) ht
  · have hw' : 0 ≤ w := le_trans (by positivity) hw
    apply le_trans _ (mul_nonneg ht hw')
    apply mul_nonpos_of_nonpos_of_nonneg _ (by positivity)
    by_cases hv' : n/2 ≤ v
    · have hx' := large_deficit hn hp (d := d)
        (by linarith [mul_le_mul_of_nonneg_left hv' hp.le])
      linarith
    · have hy' : 1 ≤ 2 * (n-v) / n := (le_div_iff₀ hn).mpr (by linarith)
      linarith

/-- With at least 90% average visits, at least 90% terminal success probability,
and n ≥ 80/p², the expected product on terminal success grows exponentially. -/
theorem expected_terminal_growth {n p : ℝ} (hn : 0 < n) (hp : 0 < p)
    (hlarge : 80 ≤ p^2 * n) (V X W : Ω → ℝ) (G : Ω → ℕ) (s : Set Ω)
    (hs : MeasurableSet s) (hgood : 9/10 ≤ μ.real s)
    (hV : Integrable V μ) (hVn : ∀ᵐ x ∂μ, V x ≤ n)
    (hvis : 9/10 * n ≤ ∫ x, V x ∂μ)
    (hX : Integrable (fun x => (X x)^2) μ)
    (hvar : (∫ x, (X x)^2 ∂μ) ≤ n)
    (hpred : ∀ᵐ x ∂μ, p * V x - G x ≤ X x)
    (hW : Integrable W μ) (hmul : ∀ᵐ x ∂μ, (3/2 : ℝ)^(G x) ≤ W x) :
    1/2 * (3/2 : ℝ)^⌊p*n/4⌋₊ ≤ ∫ x in s, W x ∂μ := by
  have hi : Integrable (s.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hs
  have hv := (((integrable_const n).sub hV).const_mul 2).div_const n
  have hx := (hX.const_mul 16).div_const ((p*n)^2)
  rw [← integral_indicator hs]
  refine le_trans ?_ (integral_mono_ae (((hi.sub hv).sub hx).mul_const ((3/2 : ℝ)^⌊p*n/4⌋₊))
    (hW.indicator hs) ?_)
  · rw [integral_mul_const, integral_sub' (hi.sub hv) hx, integral_sub' hi hv,
      integral_indicator_one hs, integral_div, integral_const_mul,
      integral_sub' (integrable_const n) hV, integral_const,
      integral_div, integral_const_mul]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hgood ⊢
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have ha : 2 * (n - ∫ x, V x ∂μ) / n ≤ 1/5 := (div_le_iff₀ hn).mpr (by linarith)
    have hb : 16 * (∫ x, (X x)^2 ∂μ) / (p*n)^2 ≤ 1/5 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hlarge hn.le]
    linarith
  · filter_upwards [hVn, hpred, hmul] with x hvn hd hw
    have ht : 0 ≤ s.indicator (1 : Ω → ℝ) x ∧ s.indicator (1 : Ω → ℝ) x ≤ 1 := by
      by_cases h : x ∈ s <;> simp [h]
    have he : s.indicator W x = s.indicator (1 : Ω → ℝ) x * W x := by
      by_cases h : x ∈ s <;> simp [h]
    rw [he]
    exact visit_lower_pointwise hn hp hvn hd ht.1 ht.2 hw

#print axioms increment_second_moment
#print axioms rare_gain_deficit
#print axioms expected_terminal_growth

end RandomChords
