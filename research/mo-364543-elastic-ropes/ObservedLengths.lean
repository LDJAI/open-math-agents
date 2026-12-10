import Distortions
open OMA.S_mo_364543 Filter Set Topology
namespace RopeResearch
noncomputable section

private def unitVector (v : E) : E := open Classical in
  if v = 0 then EuclideanSpace.single 0 (1 : ℝ) else ‖v‖⁻¹ • v

private theorem unit_norm (v : E) : ‖unitVector v‖ = 1 := by
  classical
  by_cases h : v = 0 <;> simp [unitVector,h,norm_smul]

private theorem unit_scaled (v : E) : ‖v‖ • unitVector v = v := by
  classical
  by_cases h : v = 0 <;> simp [unitVector,h,smul_smul]

private theorem distort_smul (t : ℝ) (z : E) (r : ℝ) (v : E) :
    distort t z (r • v) = r • distort t z v := by
  simp only [distort,smul_add,real_inner_smul_left,smul_smul]
  congr 2
  ring

private theorem normalized_response {t : ℝ} {z : E} (ht : t < 1) (hz : ‖z‖ ≤ 1) (v : E) :
    ‖distort t z v‖ = ‖v‖ * Real.sqrt (1 - t * inner ℝ z (unitVector v) ^ 2) := by
  have hh := norm_distort_sq ht hz (unitVector v)
  rw [unit_norm,one_pow,real_inner_comm z (unitVector v)] at hh
  rw [← hh,Real.sqrt_sq (norm_nonneg _), ← norm_smul_of_nonneg (norm_nonneg v),
    ← distort_smul,unit_scaled]

private def vec (γ : List E) (i : Fin (edges γ).length) : E :=
  ((edges γ).get i).2 - ((edges γ).get i).1

private theorem sum_map_eq {A : Type*} (l : List A) (f : A → ℝ) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  rw [← Fin.sum_ofFn]
  congr 1
  simpa [Function.comp_def] using (List.ofFn_getElem_eq_map l f).symm

private theorem total_mass (γ : List E) :
    (∑ i : Fin (edges γ).length, ‖vec γ i‖) = ropeLength γ := (sum_map_eq (edges γ) (fun e => ‖e.2-e.1‖)).symm

private theorem observed_score (γ : List E) {t : ℝ} {z : E} (ht : t < 1) (hz : ‖z‖ ≤ 1) :
    ropeLength (γ.map (distort t z)) =
      ∑ i : Fin (edges γ).length, ‖vec γ i‖ * Real.sqrt (1 - t * inner ℝ z (unitVector (vec γ i)) ^ 2) := by
  rw [placed_length_map,placedLength,sum_map_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [← distort_sub]
  exact normalized_response ht hz _

/-- For a stable placement, the length comparison becomes an equality after axial distortions,
uniformly for all sufficiently small t and axes z in the open unit ball. -/
theorem observed_lengths_of_domination {n : ℕ} (x : Fin n → E) (η : List E)
    (he : force (List.ofFn x) = force η)
    (h : ∃ U ∈ 𝓝 x, ∀ f : E → E, f ∘ x ∈ U → ropeLength ((List.ofFn x).map f) ≤ ropeLength (η.map f)) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ z : E, ‖z‖ < 1 →
      ropeLength ((List.ofFn x).map (distort t z)) = ropeLength (η.map (distort t z)) := by
  obtain ⟨U,hU,hdom⟩ := h
  filter_upwards [uniform_marks x hU,gt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t marks ht
  let γ := List.ofFn x
  let f : ℝ → ℝ := fun s => Real.sqrt (1 - t*s^2)
  have mass : (∑ i, ‖vec γ i‖) = ∑ j, ‖vec η j‖ := by
    rw [total_mass,total_mass]; exact length_eq_of_force_eq he
  have avg := axis_average_rigidity (fun i => unitVector (vec γ i)) (fun i => unitVector (vec η i))
    (fun i => ‖vec γ i‖) (fun i => ‖vec η i‖) (fun i => unit_norm _) (fun i => unit_norm _) f
    (by fun_prop) mass
  have hle (z : E) (hz : ‖z‖ < 1) := hdom (distort t z) (marks z hz.le)
  intro z hz
  rw [observed_score _ ht hz.le, observed_score _ ht hz.le]
  apply avg _ z hz
  intro w hw
  exact (observed_score γ ht hw.le).symm.le.trans ((hle w hw).trans (observed_score η ht hw.le).le)

#print axioms observed_lengths_of_domination
end
end RopeResearch
