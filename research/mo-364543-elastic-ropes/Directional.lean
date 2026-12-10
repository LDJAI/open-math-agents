import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
open Filter Topology
namespace RopeResearch

variable {I : Type*} [Fintype I]

private noncomputable def response (a c : I → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ i, a i * c i ^ k * (1 - x * c i) ^ (-(1/2 : ℝ) - k)

private lemma response_deriv (a c : I → ℝ) (k : ℕ) (x : ℝ)
    (hx : ∀ i, 1 - x * c i ≠ 0) :
    HasDerivAt (response a c k) (((1/2 : ℝ) + k) * response a c (k+1) x) x := by
  unfold response
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  have h := (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).mul_const (c i))).rpow_const
    (p := -(1/2 : ℝ) - k) (Or.inl (hx i))).const_mul (a i * c i ^ k)
  convert h using 1 <;> try rfl
  · dsimp
    push_cast
    rw [show -(1 / 2 : ℝ) - (k + 1 : ℝ) = -(1 / 2 : ℝ) - k - 1 by ring]
    rw [pow_succ]
    ring

/-- A one-axis affine distortion distinguishes the group of edges parallel to that axis.
Here cᵢ is the squared cosine to the axis and aᵢ is the signed axial force at a vertex. -/
theorem isolate_axis (a c : I → ℝ) (hc : ∀ i, c i ∈ Set.Icc 0 1)
    (agree : ∀ᶠ x : ℝ in 𝓝 0, (∑ i, a i * (1 - x * c i) ^ (-(1/2 : ℝ))) = 0) :
    (∑ i, if c i = 1 then a i else 0) = 0 := by
  classical
  have hn : ∀ k, ∀ᶠ x : ℝ in 𝓝 0, response a c k x = 0 := by
    intro k
    induction k with
    | zero => simpa [response] using agree
    | succ k ih =>
      filter_upwards [eventually_eventually_nhds.mpr ih, gt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with x hloc hx
      have hp (i : I) : 1 - x * c i ≠ 0 := by
        have H := hc i
        have hmul : x * c i < 1 := by
          by_cases h : 0 ≤ x
          · calc
              x * c i ≤ x * 1 := mul_le_mul_of_nonneg_left H.2 h
              _ < 1 := by simpa using hx
          · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) H.1) zero_lt_one
        linarith
      have hd := (response_deriv a c k x hp).deriv
      have hz := (show response a c k =ᶠ[𝓝 x] fun _ => 0 from hloc).deriv_eq
      simp at hz
      have hprod : ((1/2 : ℝ) + k) * response a c (k+1) x = 0 := hd.symm.trans hz
      exact (mul_eq_zero.mp hprod).resolve_left (by positivity)
  have hm (k : ℕ) : (∑ i, a i * c i ^ k) = 0 := by
    simpa [response] using (hn k).self_of_nhds
  have ht : Tendsto (fun k : ℕ => ∑ i, a i * c i ^ k) atTop (𝓝 (∑ i, if c i = 1 then a i else 0)) := by
    apply tendsto_finsetSum
    intro i _
    split_ifs with h
    · simpa [h] using (tendsto_const_nhds (x := a i) (f := (atTop : Filter ℕ)))
    · have hc' := tendsto_pow_atTop_nhds_zero_of_lt_one (hc i).1 (lt_of_le_of_ne (hc i).2 h)
      simpa using hc'.const_mul (a i)
  simpa only [hm] using tendsto_nhds_unique ht (by simpa only [hm] using (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ))))

#print axioms isolate_axis
end RopeResearch
