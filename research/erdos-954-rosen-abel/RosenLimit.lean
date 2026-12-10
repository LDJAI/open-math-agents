module

public import RosenSeries

public section
open Filter Finset Erdos954 OMA.S954 Asymptotics
open scoped Topology
namespace LDJAI.Rosen

@[expose] def Target : Prop := ∀ ε > (0 : ℝ),
    (fun n : ℕ => (solutionCount n : ℝ) - n) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((1:ℝ)/4 + ε))

@[expose] noncomputable def excess (n : ℕ) : ℝ := (solutionCount n : ℝ) - n
@[expose] noncomputable def meanExcess (r : ℝ) : ℝ := (1-r) * ∑' n : ℕ, excess n * r^n

private theorem excess_nonneg (n : ℕ) : 0 ≤ excess n := by
  have h := F1 n
  exact sub_nonneg.mpr (by exact_mod_cast h)

private theorem excess_bound (h : Target) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ n, excess n ≤ K + δ * Real.sqrt n := by
  have hb := h (1/8) (by norm_num)
  have hl : (fun n : ℕ => (n : ℝ)^((1:ℝ)/4 + 1/8)) =o[atTop]
      (fun n : ℕ => (n : ℝ)^((1:ℝ)/2)) := by
    apply (isLittleO_iff_tendsto' _).mpr
    · have ha := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1:ℝ)/8)).comp
          tendsto_natCast_atTop_atTop
      apply ha.congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [← Real.rpow_sub hn']
      norm_num
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
      intro hz
      exact ((Real.rpow_pos_of_pos hn' ((1:ℝ)/2)).ne' hz).elim
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hb.trans_isLittleO hl).bound hδ)
  refine ⟨(N+1:ℝ)^2, fun n => ?_⟩
  by_cases hn : N ≤ n
  · have hh := hN n hn
    change ‖excess n‖ ≤ δ * ‖(n:ℝ)^((1:ℝ)/2)‖ at hh
    rw [Real.norm_eq_abs,Real.norm_eq_abs, abs_of_nonneg (excess_nonneg n),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), ← Real.sqrt_eq_rpow] at hh
    exact hh.trans (le_add_of_nonneg_left (sq_nonneg _))
  · have hp := pc_le rosen n n
    have hnp : (n:ℝ) ≤ N := by exact_mod_cast (by omega : n ≤ N)
    have hc : (solutionCount n : ℝ) ≤ (n+1:ℝ)^2 := by exact_mod_cast hp
    unfold excess
    have hsq : (n+1:ℝ)^2 ≤ (N+1:ℝ)^2 := by gcongr
    linarith [mul_nonneg hδ.le (Real.sqrt_nonneg (n:ℝ)),Nat.cast_nonneg (α:=ℝ) n]

private theorem sum_excess {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1) :
    Summable (fun n => excess n * r^n) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (excess_nonneg n) (pow_nonneg h₀ n))
    _ (summable_count h₀ h₁)
  intro n
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) (pow_nonneg h₀ _)

private theorem mean_bound {r K δ : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1) (hδ : 0 ≤ δ)
    (h : ∀ n, excess n ≤ K + δ * Real.sqrt n) :
    Real.sqrt (1-r) * meanExcess r ≤ Real.sqrt (1-r) * K + 2*δ := by
  let t := 1-r
  let u := Real.sqrt t
  have ht : 0 < t := sub_pos.mpr h₁
  have hu : 0 < u := Real.sqrt_pos.mpr ht
  have huu : u^2 = t := Real.sq_sqrt ht.le
  have hn : ‖r‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_nonneg h₀] using h₁
  have hg := summable_geometric_of_lt_one h₀ h₁
  have hl := (hasSum_coe_mul_geometric_of_norm_lt_one hn)
  have ha := (hg.mul_left (u*K+δ)).add (hl.summable.mul_left (δ*t))
  have hb := (sum_excess h₀ h₁).mul_left u
  have hh := Summable.tsum_le_tsum (f := fun n : ℕ => u * (excess n * r^n)) (g :=
    fun n : ℕ => (u*K+δ)*r^n + (δ*t)*((n:ℝ)*r^n)) (fun n => by
      have A : u * Real.sqrt n ≤ 1 + t*n := by
        have e : (u * Real.sqrt n)^2 = t*n := by rw [mul_pow, huu, Real.sq_sqrt (Nat.cast_nonneg _)]
        nlinarith [sq_nonneg (u*Real.sqrt n-1)]
      have B := mul_le_mul_of_nonneg_left (h n) hu.le
      have C := mul_le_mul_of_nonneg_left A hδ
      have D : u * excess n ≤ u*K+δ+δ*t*n := by linarith
      calc u*(excess n*r^n) = (u*excess n)*r^n := by ring
           _ ≤ (u*K+δ+δ*t*n)*r^n := mul_le_mul_of_nonneg_right D (pow_nonneg h₀ _)
           _ = _ := by ring) hb ha
  rw [tsum_mul_left, Summable.tsum_add (hg.mul_left _) (hl.summable.mul_left _),
    tsum_mul_left, tsum_mul_left, hl.tsum_eq, tsum_geometric_of_lt_one h₀ h₁] at hh
  change u*(t*_) ≤ u*K+2*δ
  have H := mul_le_mul_of_nonneg_left hh ht.le
  change t * _ ≤ t*((u*K+δ)*t⁻¹ + δ*t*(r/t^2)) at H
  have e : t*((u*K+δ)*t⁻¹ + δ*t*(r/t^2)) = u*K+δ+δ*r := by field_simp
  rw [e] at H
  nlinarith [mul_nonneg hδ ht.le]

private theorem param : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 ≤ r ∧ r < 1 := Ico_mem_nhdsLT zero_lt_one

private theorem small_mean (h : Target) : Tendsto
    (fun r => Real.sqrt (1-r) * meanExcess r) (𝓝[<] 1) (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => 1-r) (𝓝[<] 1) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_id.mono_left (show (𝓝[<] (1:ℝ)) ≤ 𝓝 1 from nhdsWithin_le_nhds))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K,hK⟩ := excess_bound h (show 0 < ε/4 by linarith)
  have hlim := (ht.sqrt.mul_const K)
  have he : ∀ᶠ r : ℝ in 𝓝[<] 1, Real.sqrt (1-r)*K < ε/2 :=
    hlim.eventually_lt_const (by simp; linarith)
  filter_upwards [param,he] with r hr he
  have hn : 0 ≤ meanExcess r := mul_nonneg (sub_nonneg.mpr hr.2.le)
    (tsum_nonneg (fun n => mul_nonneg (excess_nonneg n) (pow_nonneg hr.1 n)))
  have hb := mean_bound hr.1 hr.2 (show 0 ≤ ε/4 by linarith) hK
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hn)]
  linarith

private noncomputable def scaled (r : ℝ) : ℝ := Real.sqrt (1-r) * mass r

private theorem root_lim : Tendsto (fun r : ℝ => Real.sqrt (1-r)) (𝓝[<] 1) (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => 1-r) (𝓝[<] 1) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_id.mono_left (show (𝓝[<] (1:ℝ)) ≤ 𝓝 1 from nhdsWithin_le_nhds))
  simpa using ht.sqrt

private theorem mass_nn {r : ℝ} (h : 0 ≤ r) : 0 ≤ mass r :=
  tsum_nonneg (fun _ => pow_nonneg h _)

private theorem scaled_eq {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1) :
    scaled r ^ 2 + (1-r)*mass (r^2) =
      2 + 2 * Real.sqrt (1-r) * (Real.sqrt (1-r) * meanExcess r) := by
  have hh := abel_identity h₀ h₁
  change mass r ^ 2 + mass (r^2) = 2/(1-r) + 2*(1-r)*_ at hh
  unfold scaled meanExcess excess
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr h₁.le)]
  field_simp [sub_ne_zero.mpr h₁.ne'] at hh
  nlinarith only [hh, Real.sq_sqrt (sub_nonneg.mpr h₁.le),
    congrArg (fun u : ℝ => 2*u*((1-r)*∑' n : ℕ, ((solutionCount n:ℝ)-n)*r^n))
      (Real.sq_sqrt (sub_nonneg.mpr h₁.le))]

private theorem scaled_lim (h : Target) : Tendsto scaled (𝓝[<] 1) (𝓝 (Real.sqrt 2)) := by
  have hsum : Tendsto (fun r => scaled r ^ 2 + (1-r)*mass (r^2)) (𝓝[<] 1) (𝓝 2) := by
    apply Filter.Tendsto.congr' (f₁:=fun r : ℝ =>
      2 + 2*Real.sqrt (1-r)*(Real.sqrt (1-r)*meanExcess r))
    · filter_upwards [param] with r hr using (scaled_eq hr.1 hr.2).symm
    · simpa using tendsto_const_nhds.add ((root_lim.const_mul 2).mul (small_mean h))
  have h4 := hsum.eventually_lt_const (show (2:ℝ)<4 by norm_num)
  have hzero : Tendsto (fun r : ℝ => (1-r)*mass (r^2)) (𝓝[<] 1) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun r : ℝ => Real.sqrt (1-r)*2) (𝓝[<] 1) (𝓝 0) by simpa using root_lim.mul_const 2)
    · filter_upwards [param] with r hr using mul_nonneg (sub_nonneg.mpr hr.2.le) (mass_nn (sq_nonneg r))
    · filter_upwards [param,h4] with r hr hr4
      have hq : r^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hr.2) (by linarith [hr.1] : 0 < 1+r)]
      have hle : mass (r^2) ≤ mass r := Summable.tsum_le_tsum
        (fun i => pow_le_pow_left₀ (sq_nonneg r) (by nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2.le)] : r^2 ≤ r) _)
        (summable_mass (sq_nonneg r) hq) (summable_mass hr.1 hr.2)
      have hscaled : scaled r ≤ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hr.2.le) (mass_nn (sq_nonneg r)),sq_nonneg (scaled r-2)]
      calc (1-r)*mass (r^2) ≤ (1-r)*mass r := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hr.2.le)
           _ = Real.sqrt (1-r)*scaled r := by
             unfold scaled
             rw [←mul_assoc, ← sq, Real.sq_sqrt (sub_nonneg.mpr hr.2.le)]
           _ ≤ _ := mul_le_mul_of_nonneg_left hscaled (Real.sqrt_nonneg _)
  have hp := (hsum.sub hzero).sqrt
  simp only [sub_zero,add_sub_cancel_right] at hp
  apply hp.congr'
  filter_upwards [param] with r hr
  exact Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (mass_nn hr.1))

/-- The original target forces a specific second-order Abel asymptotic.
The target is a hypothesis, never invoked as an axiom. -/
theorem necessary_abel_limit (h : Target) :
    Tendsto (fun r : ℝ => mass r - Real.sqrt (2/(1-r))) (𝓝[<] 1)
      (𝓝 (-1/(2*Real.sqrt 2))) := by
  have hi : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hsq : Tendsto (fun r : ℝ => r^2) (𝓝[<] 1) (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using hi.pow 2, ?_⟩
    filter_upwards [param] with r hr
    change r^2 < 1
    nlinarith [mul_pos (sub_pos.mpr hr.2) (by linarith [hr.1] : 0 < 1+r)]
  have hd : Tendsto (fun r : ℝ => Real.sqrt (1+r)) (𝓝[<] 1) (𝓝 (Real.sqrt 2)) := by
    convert ((tendsto_const_nhds (x:=(1:ℝ))).add hi).sqrt using 1; norm_num
  have hdiag : Tendsto (fun r : ℝ => Real.sqrt (1-r)*mass (r^2)) (𝓝[<] 1) (𝓝 1) := by
    have hdiv := ((scaled_lim h).comp hsq).div hd (by positivity)
    rw [div_self (by positivity : Real.sqrt (2:ℝ) ≠ 0)] at hdiv
    apply hdiv.congr'
    filter_upwards [param] with r hr
    change Real.sqrt (1-r^2)*mass (r^2)/Real.sqrt (1+r) = _
    rw [show 1-r^2 = (1-r)*(1+r) by ring, Real.sqrt_mul (sub_nonneg.mpr hr.2.le)]
    have hn : Real.sqrt (1+r) ≠ 0 := by have := hr.1; positivity
    field_simp
  have hn := ((small_mean h).const_mul 2).sub hdiag
  have hden := (scaled_lim h).add (tendsto_const_nhds (x:=Real.sqrt 2))
  have result := hn.div hden (by positivity)
  have C : (2*(0:ℝ)-1)/(Real.sqrt 2+Real.sqrt 2) = -1/(2*Real.sqrt 2) := by ring
  rw [C] at result
  apply result.congr'
  filter_upwards [param] with r hr
  let t := 1-r
  let u := Real.sqrt t
  let c := Real.sqrt 2
  have ht : 0 < t := sub_pos.mpr hr.2
  have hu : 0 < u := Real.sqrt_pos.mpr ht
  have h2 : c^2 = 2 := Real.sq_sqrt (by norm_num)
  have hu2 : u^2 = t := Real.sq_sqrt ht.le
  have hh := scaled_eq hr.1 hr.2
  change (u*mass r)^2 + t*mass (r^2) = 2+2*u*(u*meanExcess r) at hh
  change (2*(u*meanExcess r)-u*mass (r^2))/(u*mass r+c) = mass r - Real.sqrt (2/t)
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2)]
  change _ = mass r - c/u
  have hden' : u*mass r+c ≠ 0 := by
    have hm := mass_nn hr.1
    have hc : 0<c := by dsimp [c]; positivity
    positivity
  field_simp [hden',hu.ne']
  linear_combination -hh + (mass (r^2)) * (hu2.symm) + h2

/-- Nonnegative centered values arbitrarily close to 1 suffice to refute
the original conjecture. -/
theorem refute_of_frequent_nonneg
    (h : ∃ᶠ r : ℝ in 𝓝[<] 1, Real.sqrt (2/(1-r)) ≤ mass r) : ¬Target := by
  intro hc
  have he := (necessary_abel_limit hc).eventually_lt_const
    (show -1/(2*Real.sqrt (2:ℝ)) < 0 from div_neg_of_neg_of_pos (by norm_num) (by positivity))
  exact h (he.mono fun r hr hsign => (not_lt_of_ge (sub_nonneg.mpr hsign)) hr)

#print axioms necessary_abel_limit
#print axioms refute_of_frequent_nonneg
end LDJAI.Rosen
