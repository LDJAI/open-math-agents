import Directional
import Rope
open OMA.S_mo_364543 Filter Topology
namespace RopeResearch
noncomputable section

def stretch (u : E) (r : ℝ) (v : E) : E := v + ((r - 1) * inner ℝ v u) • u

theorem norm_stretch_sq {u : E} (hu : ‖u‖ = 1) (r : ℝ) (v : E) :
    ‖stretch u r v‖ ^ 2 = ‖v‖ ^ 2 + (r ^ 2 - 1) * inner ℝ v u ^ 2 := by
  rw [stretch, norm_add_sq_real, real_inner_smul_right, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
  ring

theorem axial_stretch {u : E} (hu : ‖u‖ = 1) (r : ℝ) (v : E) :
    inner ℝ (stretch u r v) u = r * inner ℝ v u := by
  rw [stretch, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
  ring

private theorem cosine_bound {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    inner ℝ v u ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have h := abs_real_inner_le_norm v u
  rw [hu, hv, mul_one, abs_le] at h
  exact ⟨sq_nonneg _,by nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ 1+inner ℝ v u by linarith [h.1])]⟩

private theorem unit_response {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {t : ℝ} (ht : t < 1) :
    inner ℝ (direction 0 (stretch u (Real.sqrt (1-t)) v)) u =
      Real.sqrt (1-t) * (inner ℝ v u * (1-t * inner ℝ v u ^ 2) ^ (-(1/2:ℝ))) := by
  have hs := norm_stretch_sq hu (Real.sqrt (1-t)) v
  rw [Real.sq_sqrt (by linarith), hv] at hs
  have hh : ‖stretch u (Real.sqrt (1-t)) v‖ ^ 2 = 1 - t * inner ℝ v u ^ 2 := by linarith
  have hx : 0 ≤ 1 - t * inner ℝ v u ^ 2 := hh ▸ sq_nonneg _
  have he : ‖stretch u (Real.sqrt (1-t)) v‖ = Real.sqrt (1-t * inner ℝ v u ^ 2) := by
    rw [← hh, Real.sqrt_sq (norm_nonneg _)]
  rw [direction, sub_zero, real_inner_smul_left, axial_stretch hu, he, Real.sqrt_eq_rpow, Real.rpow_neg hx]
  ring

/-- A vector force identity under all sufficiently small axial stretches gives the signed
force separately on each unoriented line direction through the given joint. -/
theorem recover_parallel_force {I : Type*} [Fintype I]
    (a : I → ℝ) (v : I → E) (u : E) (hu : ‖u‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (h : ∀ᶠ t : ℝ in 𝓝 0,
      ∑ i, a i • direction 0 (stretch u (Real.sqrt (1-t)) (v i)) = 0) :
    (∑ i, if inner ℝ (v i) u ^ 2 = 1 then a i * inner ℝ (v i) u else 0) = 0 := by
  apply isolate_axis (fun i => a i * inner ℝ (v i) u) (fun i => inner ℝ (v i) u ^ 2)
    (fun i => cosine_bound hu (hv i))
  filter_upwards [h,gt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht ht1
  have he := congrArg (fun w => inner ℝ w u) ht
  simp only [sum_inner, real_inner_smul_left, inner_zero_left] at he
  have hf (i : I) : a i * inner ℝ (direction 0 (stretch u (Real.sqrt (1-t)) (v i))) u =
      Real.sqrt (1-t) * (a i * inner ℝ (v i) u * (1-t * inner ℝ (v i) u ^ 2) ^ (-(1/2 : ℝ))) := by
    rw [unit_response hu (hv i) ht1]; ring
  simp_rw [hf] at he
  rw [← Finset.mul_sum] at he
  exact (mul_eq_zero.mp he).resolve_left (ne_of_gt (Real.sqrt_pos.mpr (by linarith)))

#print axioms recover_parallel_force
end
end RopeResearch
