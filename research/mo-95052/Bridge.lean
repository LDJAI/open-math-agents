import Disconnected
import Moments

/-!
# From block counts to random chords

This is a conditional reduction. Its hypotheses concern finite generations
of the selected population on a probability space carrying the original
draws and the auxiliary randomness. The paper constructs such counts using
Poisson lines. The construction itself is not formalized here.
-/

open MeasureTheory Finset

namespace RandomChords.Model

/-- Transfer a positive-probability intersection on an enlarged probability
space to the line sequence. The number of lines seen at block times may be
random. Its divergence and the link to the selected descendants are inputs. -/
theorem transfer_survival {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → Sample) (hf : Measurable f) (hlaw : μ.map f = law)
    (E : ℕ → Set Ω) (N : ℕ → Ω → ℕ)
    (counts : ∀ᵐ ω ∂μ, ∀ n, ∃ j, n ≤ N j ω)
    (link : ∀ᵐ ω ∂μ, ∀ j, ω ∈ E j → f ω ∈ survives (N j ω))
    (hp : 0 < μ (⋂ j, E j)) : ¬ terminatesAS := by
  apply not_terminatesAS_of_positive
  rw [← hlaw, Measure.map_apply hf (MeasurableSet.iInter measurableSet_survives)]
  refine hp.trans_le (measure_mono_ae ?_)
  filter_upwards [counts, link] with ω hcounts hlink hω
  apply Set.mem_iInter.mpr
  intro n
  obtain ⟨j, hj⟩ := hcounts n
  exact survives_antitone hj (hlink j (Set.mem_iInter.mp hω j))

/-- The birth index is h+1 and later correlation losses are C r^(j-h-1).
A synthetic diagonal and the substitution C ↦ C/r put these in the form
of the general second-moment lemma in Moments.lean. -/
theorem not_terminates_of_block_moments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : Ω → Sample) (hf : Measurable f) (hlaw : μ.map f = law)
    (N : ℕ → Ω → ℕ) (counts : ∀ᵐ ω ∂μ, ∀ n, ∃ j, n ≤ N j ω)
    (X : ℕ → Ω → ℝ)
    (mx : ∀ j, Measurable (X j))
    (absorbing : ∀ j ω, X j ω = 0 → X (j+1) ω = 0)
    (link : ∀ᵐ ω ∂μ, ∀ j, X j ω ≠ 0 → f ω ∈ survives (N j ω))
    (hX : ∀ n, Integrable (X n) μ)
    (hX2 : ∀ n, Integrable (fun ω => X n ω ^ 2) μ)
    {m M C r : ℝ} (hm : 1 < m) (hC : 0 ≤ C) (hr : 0 < r) (hr' : r < 1)
    (B : ℕ → ℕ → ℝ)
    (mean : ∀ j, (∫ ω, X j ω ∂μ) = m ^ j)
    (birth : ∀ h, B h (h+1) ≤ M^2 * m^h)
    (step : ∀ h j, h < j →
      B h (j+1) ≤ m^2 * (1 + C * r^(j-h-1)) * B h j)
    (pairs : ∀ j, (∫ ω, X j ω ^ 2 ∂μ) ≤ m^j + ∑ h ∈ range j, B h j) :
    ¬ terminatesAS := by
  let E : ℕ → Set Ω := fun j => {ω | X j ω ≠ 0}
  have meas : ∀ j, MeasurableSet (E j) := fun j =>
    (measurableSet_eq_fun (mx j) measurable_const).compl
  have dec : Antitone E := by
    apply antitone_nat_of_succ_le
    intro j ω hne heq
    exact hne (absorbing j ω heq)
  let T := fun h j => if h = j then M^2 * m^h else B h j
  have tb : ∀ h, T h h ≤ M^2 * m^h := by intro h; simp [T]
  have hmp : 0 < m := by linarith
  have ts : ∀ h j, h ≤ j →
      T h (j+1) ≤ m^2 * (1 + C/r * r^(j-h)) * T h j := by
    intro h j hj
    rcases hj.eq_or_lt with rfl | lt
    · simp only [T, if_neg (Nat.ne_of_lt (Nat.lt_succ_self h)), if_true,
        Nat.sub_self, pow_zero, mul_one]
      apply (birth h).trans
      exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ hm.le) (le_add_of_nonneg_right (by positivity)))
    · have he : C / r * r^(j-h) = C * r^(j-h-1) := by
        conv_lhs => rw [show j-h = j-h-1+1 by omega, pow_succ]
        field_simp
      simp only [T, if_neg lt.ne, if_neg (show h ≠ j+1 by omega), he]
      exact step h j lt
  have tp : ∀ j, (∫ ω, X j ω ^ 2 ∂μ) ≤ m^j + ∑ h ∈ range j, T h j := by
    intro j
    apply (pairs j).trans_eq
    congr 1
    exact sum_congr rfl (fun h hh => by simp [T, (mem_range.mp hh).ne])
  have supp : ∀ j, ∀ᵐ ω ∂μ, ω ∉ E j → X j ω = 0 :=
    fun _ => Filter.Eventually.of_forall fun _ h => not_not.mp h
  apply transfer_survival f hf hlaw E N counts link
  exact RandomChords.infinite_survival hm (div_nonneg hC hr.le) hr.le hr'
    T tb ts E meas dec X supp hX hX2 mean tp

/-- Conditional disproof for the topological formulation, with no assumption
of independence between the families in the actual process. -/
theorem not_blackTerminates_of_block_moments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : Ω → Sample) (hf : Measurable f) (hlaw : μ.map f = law)
    (N : ℕ → Ω → ℕ) (counts : ∀ᵐ ω ∂μ, ∀ n, ∃ j, n ≤ N j ω)
    (X : ℕ → Ω → ℝ)
    (mx : ∀ j, Measurable (X j))
    (absorbing : ∀ j ω, X j ω = 0 → X (j+1) ω = 0)
    (link : ∀ᵐ ω ∂μ, ∀ j, X j ω ≠ 0 → f ω ∈ survives (N j ω))
    (hX : ∀ n, Integrable (X n) μ)
    (hX2 : ∀ n, Integrable (fun ω => X n ω ^ 2) μ)
    {m M C r : ℝ} (hm : 1 < m) (hC : 0 ≤ C) (hr : 0 < r) (hr' : r < 1)
    (B : ℕ → ℕ → ℝ)
    (mean : ∀ j, (∫ ω, X j ω ∂μ) = m ^ j)
    (birth : ∀ h, B h (h+1) ≤ M^2 * m^h)
    (step : ∀ h j, h < j →
      B h (j+1) ≤ m^2 * (1 + C * r^(j-h-1)) * B h j)
    (pairs : ∀ j, (∫ ω, X j ω ^ 2 ∂μ) ≤ m^j + ∑ h ∈ range j, B h j) :
    ¬ blackTerminatesAS := by
  apply not_blackTerminatesAS
  exact not_terminates_of_block_moments f hf hlaw N counts X mx absorbing link
    hX hX2 hm hC hr hr' B mean birth step pairs

#print axioms not_blackTerminates_of_block_moments
#print axioms transfer_survival
#print axioms not_terminates_of_block_moments

end RandomChords.Model
