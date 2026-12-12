import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic

/-!
# Coupling estimates for a fixed block

Apply these bounds on the conditional probability space of the fresh block,
with the parent polygons fixed. Counts are cast to reals. The resampling
construction supplies an independent copy for the second parent and two
exceptional events, each indicating that at least one shared line arrived.
The mark-bias estimate instead uses a single event of any differing mark.
-/

namespace RandomChords
open MeasureTheory ProbabilityTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem count_integrable {M : ℝ} {X : Ω → ℝ} (hX : Measurable X)
    (hb : ∀ᵐ ω ∂μ, X ω ∈ Icc 0 M) : Integrable X μ := by
  refine Integrable.of_bound hX.aestronglyMeasurable M ?_
  filter_upwards [hb] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
  exact hω.2

/-- On the mismatch event the two counts differ by at most M. -/
theorem coupled_count_upper {X Y : Ω → ℝ} {M : ℝ} {E : Set Ω}
    (hX : Measurable X) (hY : Measurable Y)
    (hbX : ∀ᵐ ω ∂μ, X ω ∈ Icc 0 M) (hbY : ∀ᵐ ω ∂μ, Y ω ∈ Icc 0 M)
    (hE : MeasurableSet E) (he : ∀ᵐ ω ∂μ, ω ∉ E → X ω = Y ω) :
    (∫ ω, X ω ∂μ) ≤ (∫ ω, Y ω ∂μ) + M * μ.real E := by
  have hi : Integrable (E.indicator (fun _ : Ω => M)) μ :=
    (integrable_const M).indicator hE
  have h := count_integrable hY hbY
  refine (integral_mono_ae (count_integrable hX hbX) (h.add hi) ?_).trans_eq ?_
  · filter_upwards [hbX,hbY,he] with ω hx hy hw
    change X ω ≤ Y ω + E.indicator (fun _ => M) ω
    by_cases hm : ω ∈ E
    · rw [indicator_of_mem hm]
      exact hx.2.trans (le_add_of_nonneg_left hy.1)
    · rw [indicator_of_notMem hm, add_zero, hw hm]
  · rw [integral_add' h hi, integral_indicator_const _ hE, smul_eq_mul, mul_comm (μ.real E)]

/-- The copy Y' has the same law as Y and is independent of X.  The two
versions of Y agree outside the union of the shared-line events. No independence of E and F
is required. -/
theorem coupled_resampling {X Y Y' : Ω → ℝ} {m M rate : ℝ} {E F : Set Ω}
    (hX : Measurable X) (hY : Measurable Y) (hY' : Measurable Y')
    (hbX : ∀ᵐ ω ∂μ, X ω ∈ Icc 0 M) (hbY : ∀ᵐ ω ∂μ, Y ω ∈ Icc 0 M)
    (hbY' : ∀ᵐ ω ∂μ, Y' ω ∈ Icc 0 M)
    (hx : (∫ ω, X ω ∂μ) = m) (hy : (∫ ω, Y ω ∂μ) = m)
    (hlaw : IdentDistrib Y' Y μ μ) (hind : IndepFun X Y' μ)
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hpe : μ.real E ≤ rate) (hpf : μ.real F ≤ rate)
    (he : ∀ᵐ ω ∂μ, ω ∉ E → ω ∉ F → Y ω = Y' ω) :
    (∫ ω, X ω * Y ω ∂μ) ≤ m ^ 2 + 2 * M ^ 2 * rate := by
  have hm : ∀ Z : Ω → ℝ, (∀ᵐ ω ∂μ, Z ω ∈ Icc 0 M) →
      ∀ᵐ ω ∂μ, X ω * Z ω ∈ Icc 0 (M ^ 2) := by
    intro Z hZ
    filter_upwards [hbX,hZ] with ω a b
    rw [sq]
    exact ⟨mul_nonneg a.1 b.1, mul_le_mul a.2 b.2 b.1 (a.1.trans a.2)⟩
  have hp : μ.real (E ∪ F) ≤ 2 * rate := by
    refine (measureReal_union_le E F).trans ?_
    linarith
  have H := coupled_count_upper (hX.mul hY) (hX.mul hY') (hm Y hbY)
      (hm Y' hbY') (hE.union hF) (by
        filter_upwards [he] with ω hw
        intro h
        exact congrArg (X ω * ·) (hw (fun a => h (.inl a)) (fun a => h (.inr a))))
  simp only [Pi.mul_apply] at H
  rw [hind.integral_fun_mul_eq_mul_integral hX.aestronglyMeasurable
    hY'.aestronglyMeasurable, hlaw.integral_eq, hx, hy] at H
  linarith [mul_le_mul_of_nonneg_left hp (sq_nonneg M)]

/-- A fixed loss bound valid for every initial polygon also works with
a biased mark. R bounds the number of opportunities for a mismatch in
expectation. The bias comparison uses the counts before thinning. -/
theorem coupled_bias {X Y : Ω → ℝ} {M R q : ℝ} {E : Set Ω}
    (hM : 0 ≤ M) (hX : Measurable X) (hY : Measurable Y)
    (hbX : ∀ᵐ ω ∂μ, X ω ∈ Icc 0 M) (hbY : ∀ᵐ ω ∂μ, Y ω ∈ Icc 0 M)
    (hE : MeasurableSet E) (he : ∀ᵐ ω ∂μ, ω ∉ E → X ω = Y ω)
    (hp : μ.real E ≤ R * |q - 1/2|) :
    |(∫ ω, X ω ∂μ) - (∫ ω, Y ω ∂μ)| ≤ M * R * |q - 1/2| := by
  have ha := coupled_count_upper hX hY hbX hbY hE he
  have hb := coupled_count_upper hY hX hbY hbX hE (by
    filter_upwards [he] with ω hw using fun h => (hw h).symm)
  have hh := mul_le_mul_of_nonneg_left hp hM
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Put a geometrically decaying shared-line rate into the form needed
by the second-moment estimate. The exponent counts blocks since the split. -/
theorem resampling_decay {m M L r e : ℝ} {k : ℕ} (hm : 0 < m)
    (he : e ≤ m ^ 2 + 2 * M ^ 2 * (L * r ^ k)) :
    e ≤ m ^ 2 * (1 + (2 * M ^ 2 * L / m ^ 2) * r ^ k) := by
  refine he.trans_eq ?_
  field_simp

/-- A common tolerance for all parents with fair mean above two.
The constant M*R is the one in the coupled bias estimate. -/
theorem bias_supercritical {M R q fair biased : ℝ} (hMR : 0 < M * R)
    (hfair : 2 < fair) (hloss : |fair - biased| ≤ M * R * |q - 1/2|)
    (hq : |q - 1/2| < (1/2) / (M * R)) :
    3/2 < biased := by
  have h := (lt_div_iff₀ hMR).mp hq
  linarith [(abs_le.mp hloss).2]

#print axioms resampling_decay
#print axioms bias_supercritical
#print axioms coupled_count_upper
#print axioms coupled_resampling
#print axioms coupled_bias
end RandomChords
