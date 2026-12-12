import Model

/-!
# Positive probability of a finite run of white corner cuts
-/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped Real

namespace RandomChords.Model

def cap (z : Draw) : Prop :=
  0 < Real.cos z.1.1 ∧ 0 < Real.sin z.1.1 ∧ 0 < z.1.2 ∧
  Real.cos z.1.1 / 2 < z.1.2 ∧ Real.sin z.1.1 / 2 < z.1.2 ∧
  z.1.2 < (Real.cos z.1.1 + Real.sin z.1.1) / 2 ∧ z.2 = false

private def capRegion : Set (ℝ × ℝ) :=
  {z | 0 < Real.cos z.1 ∧ 0 < Real.sin z.1 ∧ 0 < z.2 ∧
    Real.cos z.1 / 2 < z.2 ∧ Real.sin z.1 / 2 < z.2 ∧
    z.2 < (Real.cos z.1 + Real.sin z.1) / 2}

private theorem isOpen_capRegion : IsOpen capRegion := by
  unfold capRegion
  simp only [ofPred_and]
  repeat' first | apply IsOpen.inter | exact isOpen_lt (by fun_prop) (by fun_prop)

private theorem cap_prod : {z | cap z} = capRegion ×ˢ {false} := by
  ext z
  simp only [cap, capRegion, mem_ofPred, mem_prod, mem_singleton_iff, and_assoc]

theorem measurableSet_cap : MeasurableSet {z | cap z} := by
  rw [cap_prod]
  exact isOpen_capRegion.measurableSet.prod (measurableSet_singleton _)

private theorem volume_cap_pos : 0 < volume (hitsSquare ∩ capRegion) := by
  let U := (Ioo 0 π ×ˢ Ioo (-1 : ℝ) 1) ∩ capRegion
  have ho : IsOpen U := (isOpen_Ioo.prod isOpen_Ioo).inter isOpen_capRegion
  have hn : U.Nonempty := by
    refine ⟨(π / 4, 3 * Real.cos (π / 4) / 4), ⟨⟨by dsimp; positivity,
      by dsimp; linarith [Real.pi_pos]⟩, ?_⟩, ?_⟩
    · constructor <;> dsimp <;>
        linarith [Real.cos_le_one (π / 4), Real.neg_one_le_cos (π / 4)]
    · simp only [capRegion, mem_ofPred, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have ht : 0 < Real.sqrt 2 := by positivity
      constructor <;> repeat' first | constructor | linarith
  apply (ho.measure_pos volume hn).trans_le
  apply measure_mono
  intro z hz
  refine ⟨⟨⟨Ioo_subset_Icc_self hz.1.1, Ioo_subset_Icc_self hz.1.2⟩, ?_⟩, hz.2⟩
  obtain ⟨hc, hs, hb, _, _, h⟩ := hz.2
  change |z.2| ≤ radius z.1
  rw [radius, abs_of_pos hc, abs_of_pos hs, abs_of_pos hb]
  exact h.le

theorem cap_prob : 0 < drawLaw.real {z | cap z} := by
  rw [cap_prod, drawLaw, measureReal_prod_prod, colorLaw_fair]
  apply mul_pos _ (by norm_num)
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  unfold lineLaw
  rw [cond_apply measurableSet_hitsSquare]
  exact (ENNReal.mul_pos (ENNReal.inv_pos.mpr volume_hitsSquare_ne_top).ne'
    volume_cap_pos.ne').ne'

theorem all_cap_prob (n : ℕ) :
    law.real {ω | ∀ i : Fin n, cap (ω i.val)} = (drawLaw.real {z | cap z}) ^ n := by
  have he : {ω : Sample | ∀ i : Fin n, cap (ω i.val)} =
      (↑(Finset.range n) : Set ℕ).pi (fun _ => {z | cap z}) := by
    ext ω
    simp only [mem_ofPred, mem_pi, Finset.mem_coe, Finset.mem_range]
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.val i.isLt⟩
  rw [he, measureReal_def, law, Measure.infinitePi_pi _ (fun _ _ => measurableSet_cap)]
  simp [measureReal_def, ENNReal.toReal_pow]

#print axioms cap_prob
#print axioms all_cap_prob

end RandomChords.Model

/-!
# An unconditional lower bound for every finite horizon

In a sequence of white cuts clipping the upper right corner, keep the
origin side of each line. The smallest intersection coordinate along
the top edge witnesses a fourth switch together with three old corners.
The resulting lower bound depends on n and alone cannot prove survival.
-/

open MeasureTheory
namespace RandomChords.Model
noncomputable section

def topX (z : Draw) : ℝ := (z.1.2 - Real.sin z.1.1 / 2) / Real.cos z.1.1

private theorem topX_range {z : Draw} (hc : cap z) : 0 < topX z ∧ topX z < 1/2 := by
  obtain ⟨hx, _, _, _, h, h', _⟩ := hc
  exact ⟨div_pos (sub_pos.mpr h) hx, (div_lt_iff₀ hx).mpr (by linarith)⟩

private theorem topX_slack {z : Draw} (hc : cap z) {x : ℝ} (h : x ≤ topX z) :
    0 ≤ z.1.2 - (Real.cos z.1.1 * x + Real.sin z.1.1 * (1 / 2)) := by
  have := (le_div_iff₀ hc.1).mp h
  linarith

set_option maxHeartbeats 1800000 in
theorem live_of_cap {n : ℕ} (ω : Sample) (hc : ∀ i : Fin n, cap (ω i.val)) :
    live (n := n) (fun _ => true) ω := by
  classical
  by_cases hn : n = 0
  · subst n
    have hh : ω ∈ survives 0 := by rw [survives_zero]; trivial
    obtain ⟨σ, hσ⟩ := hh
    convert hσ 0 le_rfl using 1
  let : NeZero n := ⟨hn⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin n => topX (ω i.val)) Finset.univ_nonempty
  have ⟨hpos, hlt⟩ := topX_range (hc j)
  have hcos := (hc j).1
  have hcol := (hc j).2.2.2.2.2.2
  let σ : Address n := fun _ => true
  let a : Fin 4 → Pair n :=
    ![(.inl 0, .inl ⟨3, by decide⟩), (.inl 1, .inl ⟨2, by decide⟩),
      (.inl 1, .inl ⟨3, by decide⟩), (.inr j, .inl ⟨2, by decide⟩)]
  let v : Fin 4 → Point :=
    ![(1/2,-(1/2)), (-(1/2),1/2), (-(1/2),-(1/2)), (topX (ω j.val),1/2)]
  have he : ∀ i, vertex σ (a i) ω = v i := by
    intro i
    fin_cases i <;> norm_num [v, σ, vertex, a, cross, det, plane, topX, hcos.ne']
    all_goals field_simp
  refine ⟨⟨(0, 0), ?_⟩, (four_switches_iff σ ω).mpr ⟨a, ?_, ?_⟩⟩
  · rintro (k|k)
    · fin_cases k <;> norm_num [slack, plane]
    · simpa [slack, plane] using (hc k).2.2.1
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · fin_cases i <;> simp [color, a, hcol]
    · fin_cases i <;> norm_num [a, σ, det, plane, hcos.ne']
    · rw [he]
      rintro (k|k)
      · fin_cases i <;> fin_cases k <;> norm_num [v, slack, plane] <;> linarith
      · have ht := topX_slack (hc k) (hj k (Finset.mem_univ k))
        obtain ⟨hx, hy, hz, ha, hb, _, _⟩ := hc k
        fin_cases i <;> norm_num [slack, plane, v, σ] <;> linarith
  · intro i k hik
    rw [he, he]
    fin_cases i <;> fin_cases k
    all_goals first | exact (hik rfl).elim | norm_num [v] <;> linarith

theorem survives_of_cap {n : ℕ} (ω : Sample) (hc : ∀ i : Fin n, cap (ω i.val)) :
    ω ∈ survives n := by
  refine ⟨fun _ => true, fun k hk => live_of_cap ω (n := k) ?_⟩
  exact fun i => hc (Fin.castLE hk i)

theorem finite_lower_bound (n : ℕ) :
    drawLaw.real {z | cap z} ^ n ≤ law.real (survives n) := by
  rw [← all_cap_prob]
  exact measureReal_mono (fun ω h => survives_of_cap ω h)

theorem all_finite_positive (n : ℕ) : 0 < law.real (survives n) :=
  (pow_pos cap_prob n).trans_le (finite_lower_bound n)

#print axioms live_of_cap
#print axioms survives_of_cap
#print axioms finite_lower_bound
#print axioms all_finite_positive
end
end RandomChords.Model
