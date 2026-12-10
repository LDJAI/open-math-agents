import Variational
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
open OMA.S_mo_364543 MeasureTheory Set
namespace RopeResearch

noncomputable def weight (z : E) : ℝ := max (1 - ‖z‖) 0
private theorem weight_cont : Continuous weight := (continuous_const.sub continuous_norm).max continuous_const

/-- Isometries of Euclidean volume make the mean response independent of the unit direction. -/
theorem radial_mean (F : ℝ → ℝ) {u v : E} (h : ‖u‖ = ‖v‖) :
    (∫ z : E, weight z * F (inner ℝ z u)) = ∫ z : E, weight z * F (inner ℝ z v) := by
  let R := (ℝ ∙ (u - v))ᗮ.reflection
  have hu : R u = v := Submodule.reflection_sub h
  let g := fun z : E => weight z * F (inner ℝ z v)
  have he (z : E) : g (R z) = weight z * F (inner ℝ z u) := by
    simp only [g, weight, R.norm_map]
    rw [← hu, R.inner_map_map]
  simp_rw [← he]
  exact R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding g

private theorem weighted_integrable (F : ℝ → ℝ) (hF : Continuous F) (u : E) :
    Integrable (fun z : E => weight z * F (inner ℝ z u)) := by
  have hc : Continuous (fun z : E => weight z * F (inner ℝ z u)) :=
    weight_cont.mul (hF.comp (continuous_id.inner continuous_const))
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro' (isCompact_closedBall (0 : E) 1) Metric.isClosed_closedBall
  intro z hz
  have h : 1 < ‖z‖ := by simpa [Metric.mem_closedBall, not_le] using hz
  simp [weight, max_eq_right (by linarith : 1 - ‖z‖ ≤ 0)]

/-- An inequality for all axes in the unit ball must be equality when the two sets
of unit directions have the same total length. -/
theorem axis_average_rigidity {I J : Type} [Fintype I] [Fintype J]
    (u : I → E) (v : J → E) (a : I → ℝ) (b : J → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1)
    (F : ℝ → ℝ) (hF : Continuous F) (mass : ∑ i, a i = ∑ j, b j)
    (hle : ∀ z : E, ‖z‖ < 1 →
      (∑ i, a i * F (inner ℝ z (u i))) ≤ ∑ j, b j * F (inner ℝ z (v j))) :
    ∀ z : E, ‖z‖ < 1 → (∑ i, a i * F (inner ℝ z (u i))) = ∑ j, b j * F (inner ℝ z (v j)) := by
  let e : E := EuclideanSpace.single 0 (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  let score {K : Type} [Fintype K] (w : K → E) (c : K → ℝ) (z : E) :=
    ∑ i, c i * (weight z * F (inner ℝ z (w i)))
  have sc {K : Type} [Fintype K] (w : K → E) (c : K → ℝ) :
      Continuous (score w c) := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (weight_cont.mul (hF.comp (continuous_id.inner continuous_const)))
  have si {K : Type} [Fintype K] (w : K → E) (c : K → ℝ) :
      Integrable (score w c) := by
    exact integrable_finsetSum _ (fun i _ => (weighted_integrable F hF (w i)).const_mul (c i))
  have mean {K : Type} [Fintype K] (w : K → E) (c : K → ℝ) (hw : ∀ i, ‖w i‖ = 1) :
      (∫ z, score w c z) = (∑ i, c i) * (∫ z, weight z * F (inner ℝ z e)) := by
    unfold score
    rw [integral_finsetSum, Finset.sum_mul]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_const_mul, radial_mean F ((hw i).trans he.symm)]
    · exact fun i _ => (weighted_integrable F hF (w i)).const_mul (c i)
  have factor {K : Type} [Fintype K] (w : K → E) (c : K → ℝ) (z : E) :
      score w c z = weight z * (∑ i, c i * F (inner ℝ z (w i))) := by
    simp only [score, Finset.mul_sum, mul_left_comm]
  have eqs := equal_on_rotations (μ := volume) (sc u a) (sc v b) (si u a) (si v b)
    (fun z => by
      rw [factor, factor]
      by_cases h : ‖z‖ < 1
      · exact mul_le_mul_of_nonneg_left (hle z h) (le_max_right _ _)
      · simp [weight, max_eq_right (by linarith : 1 - ‖z‖ ≤ 0)])
    (by rw [mean u a hu, mean v b hv, mass])
  intro z hz
  have h := congrFun eqs z
  rw [factor, factor] at h
  exact mul_left_cancel₀ (ne_of_gt (lt_max_of_lt_left (sub_pos.mpr hz))) h

#print axioms axis_average_rigidity
end RopeResearch
