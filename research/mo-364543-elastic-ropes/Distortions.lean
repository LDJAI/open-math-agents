import Axial
import Averaging
import StableRopes
import Touching
open OMA.S_mo_364543 Filter Topology Set
namespace RopeResearch
noncomputable section

/-- This linear map has squared length ‖v‖² - t (v·z)² for ‖z‖ ≤ 1 and |t| < 1. -/
def distort (t : ℝ) (z v : E) : E :=
  v + ((-t / (1 + Real.sqrt (1 - t * ‖z‖ ^ 2))) * inner ℝ v z) • z

private theorem disc_pos {t : ℝ} {z : E} (ht : t < 1) (hz : ‖z‖ ≤ 1) :
    0 < 1 - t * ‖z‖ ^ 2 := by
  by_cases h : 0 ≤ t
  · have hb : ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1-‖z‖), mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 1+‖z‖ by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hb h]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (sq_nonneg ‖z‖)]

theorem norm_distort_sq {t : ℝ} {z : E} (ht : t < 1) (hz : ‖z‖ ≤ 1) (v : E) :
    ‖distort t z v‖ ^ 2 = ‖v‖ ^ 2 - t * inner ℝ v z ^ 2 := by
  let s := Real.sqrt (1 - t * ‖z‖ ^ 2)
  have hs : s ^ 2 = 1 - t * ‖z‖ ^ 2 := Real.sq_sqrt (disc_pos ht hz).le
  have hd : 1+s ≠ 0 := by have : 0 ≤ s := Real.sqrt_nonneg _; linarith
  rw [distort,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  change ‖v‖ ^ 2 + 2 * (-t / (1+s) * inner ℝ v z * inner ℝ v z) + (-t / (1+s) * inner ℝ v z) ^ 2 * ‖z‖ ^ 2 = _
  field_simp [hd]
  linear_combination (t * inner ℝ v z ^ 2) * hs

theorem distort_sub (t : ℝ) (z a b : E) : distort t z (a-b) = distort t z a - distort t z b := by
  simp [distort,inner_sub_left,mul_sub,sub_smul]
  abel

theorem distort_near (t : ℝ) {z : E} (hz : ‖z‖ ≤ 1) (v : E) :
    dist (distort t z v) v ≤ |t| * ‖v‖ := by
  rw [dist_eq_norm,distort,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_mul,abs_div,abs_neg]
  have hp := Real.sqrt_nonneg (1 - t * ‖z‖ ^ 2)
  rw [abs_of_pos (by linarith : 0 < 1+Real.sqrt (1-t*‖z‖^2))]
  have hd : |t| / (1+Real.sqrt (1-t*‖z‖^2)) ≤ |t| := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [mul_nonneg (abs_nonneg t) hp]
  have hi := abs_real_inner_le_norm v z
  calc
    _ ≤ (|t| * ‖v‖) * 1 := by
      gcongr
      calc |inner ℝ v z| ≤ ‖v‖ * ‖z‖ := hi
           _ ≤ ‖v‖ := by simpa using (mul_le_mul_of_nonneg_left hz (norm_nonneg v))
    _ = _ := mul_one _

/-- A single neighborhood of zero in the distortion parameter works for all observation axes. -/
theorem uniform_marks {n : ℕ} (x : Fin n → E) {U : Set (Fin n → E)} (hU : U ∈ 𝓝 x) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ z : E, ‖z‖ ≤ 1 → distort t z ∘ x ∈ U := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
  have ht : ∀ᶠ t : ℝ in 𝓝 0, |t| * (‖x‖+1) < ε := by
    have h : Continuous (fun t : ℝ => |t| * (‖x‖+1)) := continuous_abs.mul continuous_const
    exact (h.continuousAt.eventually_lt continuousAt_const (by simpa using hε))
  filter_upwards [ht] with t ht z hz
  apply hball
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  have hi : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
  exact (distort_near t hz (x i)).trans_lt ((mul_le_mul_of_nonneg_left (by linarith : ‖x i‖ ≤ ‖x‖+1) (abs_nonneg t)).trans_lt ht)

#print axioms norm_distort_sq
#print axioms uniform_marks
end
end RopeResearch
