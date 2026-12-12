import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# Uniform eventual bound for the mean side count

This file proves the deterministic convolution estimate used in the random-chord
argument. Its input is the recurrence, not a model of the random tessellation.
The first theorem allows any nonnegative summable kernel. The second specializes
to inverse sixth powers. The cutoff time can depend on the initial configuration,
but the bound does not.
-/

namespace RandomChords
open Filter Topology Finset

private theorem tail_estimate {w S : ℕ → ℝ} {C B : ℝ}
    (hw : Summable w) (hw0 : ∀ k, 0 ≤ w k) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (j : ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, i < j) (h : ∀ i ∈ s, S i ≤ B) :
    C * (∑ i ∈ s, w (j-i) * Real.sqrt (1 + S i)) ≤
      ((C * (∑' k, w k))^2 + 1 + B) / 2 := by
  have hi : Set.InjOn (fun i : ℕ => j - i) (s : Set ℕ) := by
    intro a ha b hb hab
    have ha' := hs a ha
    have hb' := hs b hb
    change j - a = j - b at hab
    omega
  have hsum : ∑ i ∈ s, w (j - i) ≤ ∑' k, w k := by
    rw [← Finset.sum_image hi]
    exact hw.sum_le_tsum _ (fun k _ => hw0 k)
  calc
    _ ≤ C * (∑ i ∈ s, w (j - i) * Real.sqrt (1 + B)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact Finset.sum_le_sum fun i his => mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by linarith [h i his])) (hw0 _)
    _ ≤ C * ((∑' k, w k) * Real.sqrt (1 + B)) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hsum (Real.sqrt_nonneg _)) hC
    _ ≤ _ := by
      nlinarith [sq_nonneg (C * (∑' k, w k) - Real.sqrt (1 + B)),
        Real.sq_sqrt (show 0 ≤ 1 + B by linarith)]

/-- A transient error is harmless, even if the initial bound is very large.
Each application of the tail estimate halves the previous bound up to a
constant, so finitely many applications remove dependence on the initial data. -/
theorem side_bound_general {C : ℝ} {w S I : ℕ → ℝ}
    (hC : 0 ≤ C) (hw : Summable w) (hw0 : ∀ k, 0 ≤ w k)
    (hI : Tendsto I atTop (𝓝 0))
    (hrec : ∀ j, S j ≤ 1 + I j +
      C * ∑ i ∈ range j, w (j - i) * Real.sqrt (1 + S i)) :
    ∀ᶠ j in atTop, S j ≤ 8 + (C * (∑' k, w k))^2 := by
  let A := (C * (∑' k, w k))^2
  have hA : 0 ≤ A := sq_nonneg _
  obtain ⟨M, hM⟩ := hI.bddAbove_range
  let B := 3 + A + 2 * |M|
  have hB : 0 ≤ B := by unfold B; positivity
  have hglobal : ∀ j, S j ≤ B := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have he := tail_estimate (S := S) hw hw0 hC hB j (range j)
        (fun i hi => mem_range.mp hi) (fun i hi => ih i (mem_range.mp hi))
      have hm : I j ≤ |M| := le_trans (hM (Set.mem_range_self j)) (le_abs_self M)
      apply le_trans (hrec j)
      dsimp [B, A] at he ⊢
      linarith
  have improve (b : ℝ) (hb : 0 ≤ b) (h : ∀ᶠ j in atTop, S j ≤ b) :
      ∀ᶠ j in atTop, S j ≤ 3 + (A + 1 + b) / 2 := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    have hh : Tendsto (fun j : ℕ => ∑ i ∈ range N, w (j - i) * Real.sqrt (1 + S i))
        atTop (𝓝 0) := by
      have each (i : ℕ) (_hi : i ∈ range N) :
          Tendsto (fun j : ℕ => w (j - i) * Real.sqrt (1 + S i)) atTop (𝓝 (0 : ℝ)) := by
        have hsub : Tendsto (fun j : ℕ => j - i) atTop atTop := by
          apply tendsto_atTop.2
          intro m
          filter_upwards [eventually_ge_atTop (m + i)] with j hj
          omega
        simpa [Function.comp_def] using
          (hw.tendsto_atTop_zero.comp hsub).mul_const (Real.sqrt (1 + S i))
      simpa using tendsto_finsetSum (a := fun _ => (0 : ℝ)) (range N) each
    have hsmall := (hh.const_mul C).eventually_lt_const
      (show C * (0 : ℝ) < 1 by simp)
    filter_upwards [eventually_ge_atTop N, hI.eventually_lt_const zero_lt_one, hsmall]
      with j hj him hhead
    have he := tail_estimate (S := S) hw hw0 hC hb j (Ico N j)
      (fun _ hi => (mem_Ico.mp hi).2) (fun i hi => hN i (mem_Ico.mp hi).1)
    have hr := hrec j
    rw [← Finset.sum_range_add_sum_Ico _ hj, mul_add] at hr
    unfold A
    linarith
  have reduce (n : ℕ) (h : ∀ᶠ j in atTop, S j ≤ 8 + A + (n : ℝ)) :
      ∀ᶠ j in atTop, S j ≤ 8 + A := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      apply ih
      filter_upwards [improve _ (by positivity : 0 ≤ 8 + A + (↑(n+1 : ℕ) : ℝ)) h] with j hj
      push_cast at hj
      linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨n, hn⟩ := exists_nat_gt B
  apply reduce n
  exact Eventually.of_forall fun j => by linarith [hglobal j]

/-- Inverse-sixth-power version. Since the lag is positive, the kernel is exactly
the one used in the side-count recurrence. Its value at lag zero is immaterial. -/
theorem side_bound {C : ℝ} {S I : ℕ → ℝ}
    (hC : 0 ≤ C) (hI : Tendsto I atTop (𝓝 0))
    (hrec : ∀ j, S j ≤ 1 + I j +
      C * ∑ i ∈ range j, (((j - i : ℕ) : ℝ)^6)⁻¹ * Real.sqrt (1 + S i)) :
    ∀ᶠ j in atTop, S j ≤ 8 + (C * (∑' k : ℕ, ((k : ℝ)^6)⁻¹))^2 := by
  exact side_bound_general hC (Real.summable_nat_pow_inv.mpr (by decide : 1 < 6))
    (fun k => by positivity) hI hrec

#print axioms side_bound_general
#print axioms side_bound

end RandomChords
