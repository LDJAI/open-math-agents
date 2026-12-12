import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A second-moment criterion for correlated families of descendants

The inputs are expectations and inequalities, so these results do not require
independence of different parents. The separate task in any application is to
construct the process and prove the stated estimates. In particular this file
does not assume a branching-process law for random chords.
-/

namespace RandomChords

open Finset

private theorem geometric_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (n : ℕ) :
    ∑ i ∈ range n, r ^ i ≤ 1 / (1 - r) := by
  apply (le_div_iff₀ (sub_pos.mpr hr')).mpr
  rw [geom_sum_mul_neg]
  exact sub_le_self 1 (pow_nonneg hr _)

/-- For ordered pairs whose last common parent was at level h, geometric decay
of the excess correlation costs at most a fixed factor, uniformly in the age. -/
theorem pair_bound {m M C r : ℝ} (hm : 1 < m) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hr' : r < 1) (B : ℕ → ℕ → ℝ)
    (birth : ∀ h, B h h ≤ M ^ 2 * m ^ h)
    (step : ∀ h k, h ≤ k → B h (k + 1) ≤ m ^ 2 * (1 + C * r ^ (k - h)) * B h k)
    (h n : ℕ) (hn : h ≤ n) :
    B h n ≤ (m ^ n) ^ 2 * (M ^ 2 * Real.exp (C / (1 - r))) * (m⁻¹) ^ h := by
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  have aux : ∀ k, h ≤ k → B h k ≤ (m ^ k) ^ 2 * M ^ 2 * (m⁻¹) ^ h *
      Real.exp (C * ∑ i ∈ range (k - h), r ^ i) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [Nat.sub_self, range_zero, sum_empty, mul_zero, Real.exp_zero, mul_one, inv_pow]
      apply (birth h).trans_eq
      have hz := (pow_pos hm0 h).ne'
      calc
        M ^ 2 * m ^ h = M ^ 2 * m ^ h * (m ^ h * (m ^ h)⁻¹) := by
          rw [mul_inv_cancel₀ hz, mul_one]
        _ = _ := by ring
    | succ k hk ih =>
      have hx : 1 + C * r ^ (k - h) ≤ Real.exp (C * r ^ (k - h)) := by
        rw [add_comm]
        exact Real.add_one_le_exp _
      apply (step h k hk).trans
      calc
        _ ≤ m ^ 2 * (1 + C * r ^ (k - h)) *
            ((m ^ k) ^ 2 * M ^ 2 * (m⁻¹) ^ h *
              Real.exp (C * ∑ i ∈ range (k - h), r ^ i)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ m ^ 2 * Real.exp (C * r ^ (k - h)) *
            ((m ^ k) ^ 2 * M ^ 2 * (m⁻¹) ^ h *
              Real.exp (C * ∑ i ∈ range (k - h), r ^ i)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (sq_nonneg m)) (by positivity)
        _ = _ := by
          rw [Nat.succ_sub hk, sum_range_succ, mul_add, Real.exp_add, pow_succ m k]
          ring
  have hx : C * ∑ i ∈ range (n - h), r ^ i ≤ C / (1 - r) := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left
      (geometric_bound hr hr' (n - h)) hC
  exact (aux n hn).trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx)
    (by positivity)).trans_eq (by ring))

/-- If ordered off-diagonal pairs can be grouped by birth time with the given
bounds, the second moment is at most a fixed multiple of the squared mean. -/
theorem second_moment_bound {m M C r : ℝ} (hm : 1 < m) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hr' : r < 1) (B : ℕ → ℕ → ℝ)
    (birth : ∀ h, B h h ≤ M ^ 2 * m ^ h)
    (step : ∀ h k, h ≤ k → B h (k + 1) ≤ m ^ 2 * (1 + C * r ^ (k - h)) * B h k)
    (n : ℕ) :
    m ^ n + ∑ h ∈ range n, B h n ≤ (m ^ n) ^ 2 *
      (1 + M ^ 2 * Real.exp (C / (1 - r)) / (1 - m⁻¹)) := by
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  have hd : m ^ n ≤ (m ^ n) ^ 2 := by
    have h1 : 1 ≤ m ^ n := one_le_pow₀ hm.le
    nlinarith
  apply (add_le_add hd (sum_le_sum fun h hmem =>
    pair_bound hm hC hr hr' B birth step h n (mem_range.mp hmem).le)).trans
  rw [← Finset.mul_sum]
  apply (add_le_add_right (mul_le_mul_of_nonneg_left
    (geometric_bound (inv_nonneg.mpr hm0.le) (inv_lt_one_of_one_lt₀ hm) n)
    (by positivity)) _).trans_eq
  rw [div_eq_mul_inv (M ^ 2 * _), one_div]
  ring

/-- P n is the probability of a nonempty generation, first and second are
its first and second moments. The Cauchy–Schwarz hypothesis is the usual
zero-threshold Paley–Zygmund inequality. The conclusion is uniform in n. -/
theorem uniform_survival {m M C r : ℝ} (hm : 1 < m) (hC : 0 ≤ C)
    (hr : 0 ≤ r) (hr' : r < 1) (B : ℕ → ℕ → ℝ)
    (birth : ∀ h, B h h ≤ M ^ 2 * m ^ h)
    (step : ∀ h k, h ≤ k → B h (k + 1) ≤ m ^ 2 * (1 + C * r ^ (k - h)) * B h k)
    (P first second : ℕ → ℝ)
    (prob : ∀ n, 0 ≤ P n) (mean : ∀ n, first n = m ^ n)
    (pairs : ∀ n, second n ≤ m ^ n + ∑ h ∈ range n, B h n)
    (paley : ∀ n, (first n) ^ 2 ≤ P n * second n) :
    ∃ p : ℝ, 0 < p ∧ ∀ n, p ≤ P n := by
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  have hi : 0 < 1 - m⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hm)
  let K := 1 + M ^ 2 * Real.exp (C / (1 - r)) / (1 - m⁻¹)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨1 / K, by positivity, fun n => ?_⟩
  apply (div_le_iff₀ hK).mpr
  apply (mul_le_mul_iff_right₀ (show 0 < (m ^ n) ^ 2 by positivity)).mp
  calc
    _ = (first n) ^ 2 := by rw [mean n]; ring
    _ ≤ P n * second n := paley n
    _ ≤ P n * ((m ^ n) ^ 2 * K) := mul_le_mul_of_nonneg_left ((pairs n).trans
      (second_moment_bound hm hC hr hr' B birth step n)) (prob n)
    _ = _ := by ring

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Cauchy–Schwarz for a random variable supported on a measurable event.
The quadratic proof also covers events of measure zero. -/
theorem supported_cauchy {E : Set Ω} {X : Ω → ℝ} (hE : MeasurableSet E)
    (supp : ∀ᵐ ω ∂μ, ω ∉ E → X ω = 0) (hX : Integrable X μ)
    (hX2 : Integrable (fun ω => X ω ^ 2) μ) :
    (∫ ω, X ω ∂μ) ^ 2 ≤ μ.real E * ∫ ω, X ω ^ 2 ∂μ := by
  have h : discrim (μ.real E) (-2 * ∫ ω, X ω ∂μ) (∫ ω, X ω ^ 2 ∂μ) ≤ 0 := by
    apply discrim_le_zero
    intro t
    have hi : Integrable (E.indicator (fun _ => t * t)) μ :=
      (integrable_const _).indicator hE
    have hle : (fun ω => 2 * t * X ω) ≤ᵐ[μ]
        (fun ω => E.indicator (fun _ => t * t) ω + X ω ^ 2) := by
      filter_upwards [supp] with ω hω
      by_cases hmem : ω ∈ E
      · rw [Set.indicator_of_mem hmem]
        nlinarith [sq_nonneg (X ω - t)]
      · simp [Set.indicator_of_notMem hmem, hω hmem]
    have h' := integral_mono_ae (hX.const_mul (2 * t)) (hi.add hX2) hle
    simp only [Pi.add_apply] at h'
    rw [integral_const_mul, integral_add hi hX2, integral_indicator_const _ hE,
      smul_eq_mul] at h'
    nlinarith only [h']
  unfold discrim at h
  nlinarith only [h]

/-- A uniform positive lower bound survives a decreasing intersection. -/
theorem positive_intersection {E : ℕ → Set Ω}
    (hE : ∀ n, MeasurableSet (E n)) (dec : Antitone E)
    (lower : ∃ p : ℝ, 0 < p ∧ ∀ n, p ≤ μ.real (E n)) :
    0 < μ (⋂ n, E n) := by
  obtain ⟨p, hp, hpE⟩ := lower
  rw [dec.measure_iInter (fun n => (hE n).nullMeasurableSet) ⟨0, measure_ne_top μ _⟩]
  refine (ENNReal.ofReal_pos.mpr hp).trans_le (le_iInf fun n => ?_)
  exact (ENNReal.ofReal_le_ofReal (hpE n)).trans_eq
    (ENNReal.ofReal_toReal (measure_ne_top μ _))

/-- An infinite-horizon survival criterion. The count X n may be the size
of a selected subfamily, so it only needs to vanish outside the survival
event E n. The pair and first moment bounds are application-specific. -/
theorem infinite_survival {m M C r : ℝ} (hm : 1 < m) (hC : 0 ≤ C)
    (hr : 0 ≤ r) (hr' : r < 1) (B : ℕ → ℕ → ℝ)
    (birth : ∀ h, B h h ≤ M ^ 2 * m ^ h)
    (step : ∀ h k, h ≤ k → B h (k + 1) ≤ m ^ 2 * (1 + C * r ^ (k - h)) * B h k)
    (E : ℕ → Set Ω) (hE : ∀ n, MeasurableSet (E n)) (dec : Antitone E)
    (X : ℕ → Ω → ℝ) (supp : ∀ n, ∀ᵐ ω ∂μ, ω ∉ E n → X n ω = 0)
    (hX : ∀ n, Integrable (X n) μ)
    (hX2 : ∀ n, Integrable (fun ω => X n ω ^ 2) μ)
    (mean : ∀ n, (∫ ω, X n ω ∂μ) = m ^ n)
    (pairs : ∀ n, (∫ ω, X n ω ^ 2 ∂μ) ≤ m ^ n + ∑ h ∈ range n, B h n) :
    0 < μ (⋂ n, E n) := by
  apply positive_intersection hE dec
  exact uniform_survival hm hC hr hr' B birth step (fun n => μ.real (E n))
    (fun n => ∫ ω, X n ω ∂μ) (fun n => ∫ ω, X n ω ^ 2 ∂μ)
    (fun _ => measureReal_nonneg) mean pairs
    (fun n => supported_cauchy (hE n) (supp n) (hX n) (hX2 n))

#print axioms pair_bound
#print axioms second_moment_bound
#print axioms uniform_survival
#print axioms supported_cauchy
#print axioms positive_intersection
#print axioms infinite_survival

end RandomChords
