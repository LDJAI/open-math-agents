import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic

/-!
# Charging surviving sides to arrivals

The input is a pathwise upper bound on the side count by the initial sides
and arrivals in earlier blocks, charged only on two-side survival events.
Event probabilities and the uniform second moment of arrivals give the
first-moment recurrence used in Sides.lean. No independence is needed.
-/

namespace RandomChords.Charges

open MeasureTheory Finset Filter Topology
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B C : ℝ}

/-- Cauchy-Schwarz on the event E, obtained by integrating a nonnegative
quadratic in a constant t. The zero-probability case is included. -/
theorem charge_cauchy [IsFiniteMeasure μ] {K : Ω → ℝ} (E : Set Ω)
    (hK : Integrable K μ) (hK2 : Integrable (fun x => (K x)^2) μ) :
    (∫ x in E, K x ∂μ)^2 ≤ μ.real E * (∫ x, (K x)^2 ∂μ) := by
  have hd : discrim (μ.real E) (-2 * ∫ x in E, K x ∂μ) (∫ x in E, (K x)^2 ∂μ) ≤ 0 := by
    apply discrim_le_zero
    intro t
    have hle : (fun x => 2*t * K x) ≤ᵐ[μ.restrict E] (fun x => t*t + (K x)^2) :=
      Eventually.of_forall fun x => by nlinarith [sq_nonneg (K x - t)]
    have hc : Integrable (fun _ : Ω => t*t) (μ.restrict E) := integrable_const _
    have hs : Integrable (fun x => (K x)^2) (μ.restrict E) := hK2.integrableOn
    have h := integral_mono_ae ((hK.const_mul (2*t)).integrableOn) (hc.add hs) hle
    rw [integral_const_mul, integral_add' hc hs, setIntegral_const, smul_eq_mul] at h
    linarith
  unfold discrim at hd
  have hs : (∫ x in E, (K x)^2 ∂μ) ≤ ∫ x, (K x)^2 ∂μ :=
    setIntegral_le_integral hK2 (Eventually.of_forall fun _ => sq_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (measureReal_nonneg (s := E)))
  linarith

/-- A probability cost of order k⁻²⁰ more than suffices to give the
inverse-sixth-power kernel in the recurrence. -/
theorem charge_estimate [IsFiniteMeasure μ] {K : Ω → ℝ} {u : ℝ} {k : ℕ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hu : 0 ≤ u) (hk : 1 ≤ k)
    (E : Set Ω) (hK : Integrable K μ) (hK2 : Integrable (fun x => (K x)^2) μ)
    (hm : (∫ x, (K x)^2 ∂μ) ≤ B)
    (hE : μ.real E ≤ C * ((k : ℝ)^20)⁻¹ * (1 + u)) :
    (∫ x in E, K x ∂μ) ≤ Real.sqrt (B*C) * (((k : ℝ)^6)⁻¹ * Real.sqrt (1+u)) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hpow : ((k : ℝ)^20)⁻¹ ≤ ((k : ℝ)^12)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hk' (by decide))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    ← inv_pow, ← pow_mul]
  calc
    _ ≤ μ.real E * (∫ x, (K x)^2 ∂μ) := charge_cauchy E hK hK2
    _ ≤ μ.real E * B := mul_le_mul_of_nonneg_left hm measureReal_nonneg
    _ ≤ (C * ((k : ℝ)^20)⁻¹ * (1+u)) * B := mul_le_mul_of_nonneg_right hE hB
    _ ≤ (C * ((k : ℝ)^12)⁻¹ * (1+u)) * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hC) (by positivity)) hB
    _ = _ := by ring

/-- Data for a single starting polygon. S and K are real-valued counts.
The event initial j records survival of two initial sides. The event pair i j
records survival of two sides with the younger born in block i. -/
structure Process (μ : Measure Ω) (B C : ℝ) where
  S : ℕ → Ω → ℝ
  K : ℕ → Ω → ℝ
  initial : ℕ → Set Ω
  pair : ℕ → ℕ → Set Ω
  initial_meas : ∀ j, MeasurableSet (initial j)
  pair_meas : ∀ i j, i < j → MeasurableSet (pair i j)
  S_nonneg : ∀ j, 0 ≤ᵐ[μ] S j
  S_int : ∀ j, Integrable (S j) μ
  K_int : ∀ i, Integrable (K i) μ
  K2_int : ∀ i, Integrable (fun x => (K i x)^2) μ
  moment : ∀ i, (∫ x, (K i x)^2 ∂μ) ≤ B
  pair_bound : ∀ i j, i < j → μ.real (pair i j) ≤
    C * (((j-i : ℕ) : ℝ)^20)⁻¹ * (1 + ∫ x, S i x ∂μ)
  charge : ∀ j, ∀ᵐ x ∂μ, S j x ≤ 1 + (initial j).indicator (S 0) x +
    ∑ i ∈ range j, (pair i j).indicator (K i) x

def Process.mean (P : Process μ B C) (j : ℕ) := ∫ x, P.S j x ∂μ

def Process.error (P : Process μ B C) (j : ℕ) := ∫ x in P.initial j, P.S 0 x ∂μ

/-- First-moment inequality for each individual starting cell. -/
theorem single_recurrence [IsProbabilityMeasure μ] (hB : 0 ≤ B) (hC : 0 ≤ C)
    (P : Process μ B C) (j : ℕ) :
    P.mean j ≤ 1 + P.error j +
      Real.sqrt (B*C) * ∑ i ∈ range j, (((j-i : ℕ) : ℝ)^6)⁻¹ * Real.sqrt (1 + P.mean i) := by
  have hs := (P.S_int 0).indicator (P.initial_meas j)
  have hi : ∀ i ∈ range j, Integrable ((P.pair i j).indicator (P.K i)) μ :=
    fun i h => (P.K_int i).indicator (P.pair_meas i j (mem_range.mp h))
  have ht := integrable_finsetSum (range j) hi
  have ho : Integrable (fun _ : Ω => (1:ℝ)) μ := integrable_const _
  have he := integral_mono_ae (P.S_int j) ((ho.add hs).add ht) (P.charge j)
  rw [integral_add' (ho.add hs) ht, integral_add' ho hs,
    integral_finsetSum _ hi, integral_indicator (P.initial_meas j),
    integral_const, probReal_univ, one_smul] at he
  apply he.trans
  apply add_le_add_right
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i him
  have hij := mem_range.mp him
  rw [integral_indicator (P.pair_meas i j hij)]
  exact charge_estimate hB hC (integral_nonneg_of_ae (P.S_nonneg i)) (by omega)
    _ (P.K_int i) (P.K2_int i) (P.moment i) (P.pair_bound i j hij)

variable {ι : Type*} {ν : ι → Measure Ω} {p : ℕ → ℝ} {M : ℝ}

/-- Supremum of the expected number of sides over a family of starting cells. -/
def familyMean (P : ∀ a, Process (ν a) B C) (j : ℕ) := ⨆ a, (P a).mean j

def familyError (P : ∀ a, Process (ν a) B C) (j : ℕ) := ⨆ a, (P a).error j

variable [∀ a, IsProbabilityMeasure (ν a)]

private theorem initial_le (P : ∀ a, Process (ν a) B C) (hM : 0 ≤ M)
    (hstart : ∀ a, ∀ᵐ x ∂ν a, (P a).S 0 x ≤ M)
    (hprob : ∀ a j, (ν a).real ((P a).initial j) ≤ p j) (a : ι) (j : ℕ) :
    (P a).error j ≤ p j * M := by
  have hc : IntegrableOn (fun _ : Ω => M) ((P a).initial j) (ν a) :=
    (integrable_const _).integrableOn
  have hl := setIntegral_mono_ae ((P a).S_int 0).integrableOn hc (hstart a)
  rw [setIntegral_const, smul_eq_mul] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right (hprob a j) hM)

private theorem error_bdd (P : ∀ a, Process (ν a) B C) (hM : 0 ≤ M)
    (hstart : ∀ a, ∀ᵐ x ∂ν a, (P a).S 0 x ≤ M)
    (hprob : ∀ a j, (ν a).real ((P a).initial j) ≤ p j) (j : ℕ) :
    BddAbove (Set.range fun a => (P a).error j) := by
  refine ⟨p j * M, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact initial_le P hM hstart hprob a j

/-- An initially bounded number of sides and uniform decay of the initial-pair
probability imply uniform decay of the initial term in the recurrence. -/
theorem error_tendsto_zero [Nonempty ι] (P : ∀ a, Process (ν a) B C) (hM : 0 ≤ M)
    (hstart : ∀ a, ∀ᵐ x ∂ν a, (P a).S 0 x ≤ M)
    (hprob : ∀ a j, (ν a).real ((P a).initial j) ≤ p j)
    (hp : Tendsto p atTop (𝓝 0)) :
    Tendsto (familyError P) atTop (𝓝 0) := by
  have hu : Tendsto (fun j => p j * M) atTop (𝓝 0) := by simpa using hp.mul_const M
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · intro j
    obtain ⟨a⟩ := ‹Nonempty ι›
    have he : 0 ≤ (P a).error j := integral_nonneg_of_ae (ae_restrict_of_ae ((P a).S_nonneg 0))
    exact he.trans (le_ciSup (error_bdd P hM hstart hprob j) a)
  · intro j
    exact ciSup_le fun a => initial_le P hM hstart hprob a j

/-- Simultaneously justify the finite suprema and the uniform recurrence.
The coefficient depends only on the moment and pair bounds B and C,
independently of the starting family, its initial side bound, and p. -/
theorem uniform_recurrence [Nonempty ι] (P : ∀ a, Process (ν a) B C)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hstart : ∀ a, ∀ᵐ x ∂ν a, (P a).S 0 x ≤ M)
    (hprob : ∀ a j, (ν a).real ((P a).initial j) ≤ p j) (j : ℕ) :
    BddAbove (Set.range fun a => (P a).mean j) ∧
    familyMean P j ≤ 1 + familyError P j + Real.sqrt (B*C) *
      ∑ i ∈ range j, (((j-i : ℕ) : ℝ)^6)⁻¹ * Real.sqrt (1 + familyMean P i) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have he (a : ι) : (P a).mean j ≤ 1 + familyError P j + Real.sqrt (B*C) *
        ∑ i ∈ range j, (((j-i : ℕ) : ℝ)^6)⁻¹ * Real.sqrt (1 + familyMean P i) := by
      apply (single_recurrence hB hC (P a) j).trans
      apply add_le_add
      · exact add_le_add_right (le_ciSup (error_bdd P hM hstart hprob j) a) _
      · apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        apply Finset.sum_le_sum
        intro i him
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.sqrt_le_sqrt
        exact add_le_add_right (le_ciSup (ih i (mem_range.mp him)).1 a) _
    refine ⟨?_, ciSup_le he⟩
    exact ⟨_, Set.forall_mem_range.mpr he⟩

#print axioms charge_cauchy
#print axioms charge_estimate
#print axioms single_recurrence
#print axioms error_tendsto_zero
#print axioms uniform_recurrence

end
end RandomChords.Charges
