module

public import RosenAbel

public section
open Filter Finset Erdos954 OMA.S954
open scoped Topology

namespace LDJAI.Rosen

@[expose] noncomputable def mass (r : ℝ) : ℝ := ∑' i, r ^ rosen i

theorem summable_mass {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1) :
    Summable (fun i => r ^ rosen i) :=
  Summable.of_nonneg_of_le (fun _ => pow_nonneg h₀ _) (fun i =>
    pow_le_pow_of_le_one h₀ h₁.le (idle i)) (summable_geometric_of_lt_one h₀ h₁)

private theorem count_bound (n : ℕ) : (solutionCount n : ℝ) ≤ (n+1:ℝ)^2 := by
  have h := Finset.card_filter_le ((range (n+1)) ×ˢ (range (n+1)))
    (fun (p : ℕ × ℕ) => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ n)
  exact_mod_cast (show solutionCount n ≤ (n+1)^2 by simpa [solutionCount,pairCount,pow_two] using h)

theorem summable_count {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1) :
    Summable (fun n => (solutionCount n : ℝ) * r^n) := by
  have hn : ‖r‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_nonneg h₀] using h₁
  have h (k : ℕ) := summable_pow_mul_geometric_of_norm_lt_one k hn
  have hsum := ((h 2).add ((h 1).mul_left 2)).add (summable_geometric_of_lt_one h₀ h₁)
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ hsum
  intro n
  calc (solutionCount n : ℝ) * r^n ≤ (n+1:ℝ)^2 * r^n :=
         mul_le_mul_of_nonneg_right (count_bound n) (pow_nonneg h₀ _)
       _ = _ := by simp only [pow_one]; ring

theorem prefix_tendsto {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1) :
    Tendsto (fun L => prefixMass L r) atTop (𝓝 (mass r)) :=
  (summable_mass h₀ h₁).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- Infinite Abel identity for the exact pair-count excess in Erdős 954. -/
theorem abel_identity {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1) :
    mass r ^ 2 + mass (r^2) = 2/(1-r) +
      2*(1-r)*(∑' n : ℕ, ((solutionCount n : ℝ)-n)*r^n) := by
  have hq : r^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr h₁) (by linarith : 0 < 1+r)]
  have hm := prefix_tendsto h₀ h₁
  have hm2 := prefix_tendsto (sq_nonneg r) hq
  have hs := (summable_count h₀ h₁).hasSum.tendsto_sum_nat
  have he := (((hm.pow 2).add hm2).sub (tendsto_const_nhds (x := (2:ℝ)))).sub
    (hs.const_mul (2*(1-r)))
  have hp (k : ℕ) := tendsto_pow_const_mul_const_pow_of_lt_one k h₀ h₁
  have ht : Tendsto (fun L : ℕ => 2*(L+1:ℝ)^2*r^L) atTop (𝓝 0) := by
    have lim := (((hp 2).add ((hp 1).const_mul 2)).add (hp 0)).const_mul 2
    norm_num at lim
    apply lim.congr'
    filter_upwards with n
    ring
  have he0 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun L => (finite_abel L h₀ h₁.le).1) (fun L => (finite_abel L h₀ h₁.le).2)
  have eq := tendsto_nhds_unique he he0
  have hn : ‖r‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_nonneg h₀] using h₁
  have hlin := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  simp only [pow_one] at hlin
  simp_rw [sub_mul]
  rw [Summable.tsum_sub (summable_count h₀ h₁) hlin, tsum_coe_mul_geometric_of_norm_lt_one hn]
  have hne : 1-r ≠ 0 := by linarith
  field_simp [hne] at eq ⊢
  linear_combination (1-r) * eq

#print axioms abel_identity
end LDJAI.Rosen
