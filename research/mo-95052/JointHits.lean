import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Haar measure of lines hitting two separated sets

Our line parameters are the normal angle θ between 0 and π and the signed
offset b, with measure dθ db. The duplicated boundary direction is null.
The disk bound follows by estimating allowable angles and then integrating
over offsets. No assumptions on the distribution of cell shapes are needed.
-/

noncomputable section
namespace RandomChords.JointHits

open Set MeasureTheory
open scoped ENNReal Real

abbrev Point := ℝ × ℝ

def projection (x : Point) (θ : ℝ) : ℝ := x.1 * Real.cos θ + x.2 * Real.sin θ
def sqDist (x y : Point) := (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2

/-- The projections of the disk centers must be within two radii. -/
def angles (x y : Point) (d : ℝ) : Set ℝ :=
  Icc 0 π ∩ {θ | |projection x θ - projection y θ| ≤ 2 * d}

/-- Normal equation description of the lines meeting both closed disks. -/
def disks (x y : Point) (d : ℝ) : Set (ℝ × ℝ) :=
  {w | w.1 ∈ Icc 0 π ∧ |projection x w.1 - w.2| ≤ d ∧
    |projection y w.1 - w.2| ≤ d}

/-- An actual common line through two sets, with no measurability
assumption on the sets. The final bound also applies to outer measure. -/
def hits (X Y : Set Point) : Set (ℝ × ℝ) :=
  {w | w.1 ∈ Icc 0 π ∧ (∃ u ∈ X, projection u w.1 = w.2) ∧
    ∃ v ∈ Y, projection v w.1 = w.2}

theorem measurable_angles (x y : Point) (d : ℝ) : MeasurableSet (angles x y d) := by
  unfold angles projection
  exact measurableSet_Icc.inter (measurableSet_le (by fun_prop) measurable_const)

theorem measurable_disks (x y : Point) (d : ℝ) : MeasurableSet (disks x y d) := by
  unfold disks projection
  rw [ofPred_and, ofPred_and]
  exact (measurable_fst measurableSet_Icc).inter ((measurableSet_le
    (by fun_prop) measurable_const).inter (measurableSet_le (by fun_prop) measurable_const))

private def arc (a r : ℝ) : Set ℝ := Icc (a - r) (a + r)
private theorem volume_arc (a r : ℝ) : volume (arc a r) = ENNReal.ofReal (2 * r) := by
  rw [arc, Real.volume_Icc, show a + r - (a - r) = 2 * r by ring]

private theorem arc_of_sine {θ a t : ℝ} (hθ : |θ - a| ≤ π / 2)
    (h : |Real.sin (θ - a)| ≤ t) : θ ∈ arc a (π / 2 * t) := by
  have hb : |θ - a| ≤ π / 2 * t := by
    have hm := mul_le_mul_of_nonneg_left ((Real.mul_abs_le_abs_sin hθ).trans h)
      Real.pi_div_two_pos.le
    rw [← mul_assoc, show π / 2 * (2 / π) = 1 by field_simp, one_mul] at hm
    exact hm
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  exact ⟨by linarith, by linarith⟩

/-- The cosine restriction lies in three short intervals because
the angle difference lies between −π and 2π. -/
private theorem cosine_cover {θ a t : ℝ} (ha : |a| ≤ π) (hθ : θ ∈ Icc 0 π)
    (h : |Real.cos (θ - a)| ≤ t) :
    θ ∈ arc (a - π / 2) (π / 2 * t) ∪ arc (a + π / 2) (π / 2 * t) ∪
      arc (a + 3 * π / 2) (π / 2 * t) := by
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hθ₁,hθ₂⟩ := hθ
  rcases le_or_gt (θ - a) 0 with he|he
  · left; left
    apply arc_of_sine (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [show θ - (a - π / 2) = θ - a + π / 2 by ring, Real.sin_add_pi_div_two]
    exact h
  rcases le_or_gt (θ - a) π with he'|he'
  · left; right
    apply arc_of_sine (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [show θ - (a + π / 2) = θ - a - π / 2 by ring, Real.sin_sub_pi_div_two, abs_neg]
    exact h
  · right
    apply arc_of_sine (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [show θ - (a + 3 * π / 2) = θ - a - π / 2 - π by ring,
      Real.sin_sub_pi, Real.sin_sub_pi_div_two, neg_neg]
    exact h

private def displacement (x y : Point) : ℂ := ⟨x.1 - y.1, x.2 - y.2⟩
private theorem norm_displacement (x y : Point) :
    ‖displacement x y‖ ^ 2 = sqDist x y := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [displacement, sqDist, pow_two]

private theorem projected_difference (x y : Point) (θ : ℝ) :
    projection x θ - projection y θ =
      ‖displacement x y‖ * Real.cos (θ - (displacement x y).arg) := by
  rw [Real.cos_sub, mul_add, mul_left_comm _ (Real.cos θ),
    mul_left_comm _ (Real.sin θ), Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  simp only [displacement, projection]
  ring

variable {x y : Point} {d g : ℝ}

/-- An angular measure bound, including the case when the disks overlap. -/
theorem angle_rate (hd : 0 ≤ d) (hg : 0 < g) (hsep : g ^ 2 ≤ sqDist x y) :
    volume (angles x y d) ≤ ENNReal.ofReal (6 * π * d / g) := by
  let v := displacement x y
  let a := v.arg
  let r := π / 2 * (2 * d / g)
  have hr : 0 ≤ r := by unfold r; positivity
  have hgv : g ≤ ‖v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    exact hsep.trans_eq (norm_displacement x y).symm
  have hsub : angles x y d ⊆ arc (a - π / 2) r ∪ arc (a + π / 2) r ∪
      arc (a + 3 * π / 2) r := by
    rintro θ ⟨hθ,h⟩
    apply cosine_cover (Complex.abs_arg_le_pi v) hθ
    change |projection x θ - projection y θ| ≤ 2 * d at h
    rw [projected_difference, abs_mul, abs_of_nonneg (norm_nonneg _)] at h
    rw [le_div_iff₀ hg, mul_comm]
    exact (mul_le_mul_of_nonneg_right hgv (abs_nonneg _)).trans h
  apply (measure_mono hsub).trans
  apply (measure_union_le _ _).trans
  apply (add_le_add_left (measure_union_le _ _) _).trans
  rw [volume_arc, volume_arc, volume_arc, ← ENNReal.ofReal_add (by positivity)
    (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by unfold r; ring))

/-- Lebesgue area dθ db of all lines hitting both closed disks is
at most 12π d²/g. -/
theorem disk_rate (hd : 0 ≤ d) (hg : 0 < g) (hsep : g ^ 2 ≤ sqDist x y) :
    volume (disks x y d) ≤ ENNReal.ofReal (12 * π * d ^ 2 / g) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurable_disks x y d)]
  calc
    _ ≤ ∫⁻ θ : ℝ, (angles x y d).indicator (fun _ => ENNReal.ofReal (2 * d)) θ := by
      apply lintegral_mono
      intro θ
      by_cases hθ : θ ∈ angles x y d
      · rw [indicator_of_mem hθ, ← volume_arc (projection x θ)]
        apply measure_mono
        rintro b ⟨_,hx,_⟩
        change |projection x θ - b| ≤ d at hx
        obtain ⟨hl,hu⟩ := abs_le.mp hx
        exact ⟨by linarith, by linarith⟩
      · rw [indicator_of_notMem hθ]
        have hempty : Prod.mk θ ⁻¹' disks x y d = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          rintro b ⟨ht,hx,hy⟩
          apply hθ
          refine ⟨ht, (abs_sub_le (projection x θ) b (projection y θ)).trans ?_⟩
          rw [abs_sub_comm b, two_mul]
          exact add_le_add hx hy
        change volume (Prod.mk θ ⁻¹' disks x y d) ≤ 0
        rw [hempty, measure_empty]
    _ = ENNReal.ofReal (2 * d) * volume (angles x y d) :=
      lintegral_indicator_const (measurable_angles x y d) _
    _ ≤ ENNReal.ofReal (2 * d) * ENNReal.ofReal (6 * π * d / g) :=
      mul_le_mul_right (angle_rate hd hg hsep) _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

theorem projection_lipschitz (θ : ℝ) (hd : 0 ≤ d) (h : sqDist x y ≤ d ^ 2) :
    |projection x θ - projection y θ| ≤ d := by
  rw [projected_difference, abs_mul, abs_of_nonneg (norm_nonneg _)]
  have he : ‖displacement x y‖ ≤ d :=
    le_of_sq_le_sq ((norm_displacement x y).trans_le h) hd
  exact (mul_le_mul he (Real.abs_cos_le_one _) (abs_nonneg _) hd).trans_eq (mul_one _)

/-- For arbitrary subsets of the two disks, the same estimate applies
to the set of actual joint hits. For cells one may take x and y inside
the cells and d any common upper bound on their Euclidean diameters. -/
theorem joint_hit_rate {X Y : Set Point} (hd : 0 ≤ d) (hg : 0 < g)
    (hsep : g ^ 2 ≤ sqDist x y)
    (hX : ∀ u ∈ X, sqDist x u ≤ d ^ 2) (hY : ∀ v ∈ Y, sqDist y v ≤ d ^ 2) :
    volume (hits X Y) ≤ ENNReal.ofReal (12 * π * d ^ 2 / g) := by
  apply le_trans _ (disk_rate hd hg hsep)
  apply measure_mono
  rintro w ⟨hθ,⟨u,hu,he⟩,⟨v,hv,hf⟩⟩
  exact ⟨hθ, he ▸ projection_lipschitz w.1 hd (hX u hu),
    hf ▸ projection_lipschitz w.1 hd (hY v hv)⟩

#print axioms angle_rate
#print axioms disk_rate
#print axioms joint_hit_rate

/-- Lines whose direction is in S and whose distance to x is at most d. -/
def restrictedHits (x : Point) (S : Set ℝ) (d : ℝ) : Set (ℝ × ℝ) :=
  {w | w.1 ∈ S ∧ |projection x w.1 - w.2| ≤ d}

theorem restricted_rate (x : Point) {S : Set ℝ} (hs : MeasurableSet S) (d : ℝ) :
    volume (restrictedHits x S d) = ENNReal.ofReal (2 * d) * volume S := by
  have hm : MeasurableSet (restrictedHits x S d) := by
    unfold restrictedHits projection
    rw [ofPred_and]
    exact (measurable_fst hs).inter (measurableSet_le (by fun_prop) measurable_const)
  rw [Measure.volume_eq_prod, Measure.prod_apply hm, ← lintegral_indicator_const hs]
  apply lintegral_congr
  intro θ
  by_cases hθ : θ ∈ S
  · rw [indicator_of_mem hθ, ← volume_arc (projection x θ)]
    have he : Prod.mk θ ⁻¹' restrictedHits x S d = arc (projection x θ) d := by
      ext b
      change (θ ∈ S ∧ |projection x θ - b| ≤ d) ↔
        projection x θ - d ≤ b ∧ b ≤ projection x θ + d
      rw [and_iff_right hθ, abs_le]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    exact congrArg volume he
  · have he : Prod.mk θ ⁻¹' restrictedHits x S d = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun _ h => hθ h.1
    rw [indicator_of_notMem hθ]
    exact (congrArg volume he).trans measure_empty

/-- The complete angular range gives the exact rate 2πr for a disk. -/
theorem disk_hit_rate (x : Point) (r : ℝ) :
    volume (restrictedHits x (Icc 0 π) r) = ENNReal.ofReal (2 * π * r) := by
  rw [restricted_rate x measurableSet_Icc, Real.volume_Icc, sub_zero,
    mul_comm, ← ENNReal.ofReal_mul Real.pi_pos.le]
  congr 1
  ring

def smallAngles (α s : ℝ) := Icc 0 π ∩ {θ | |Real.sin (θ - α)| ≤ s}

/-- A near-parallel direction to a given side has an absolute sine at most s.
This follows from the two-center angular estimate with unit separation. -/
theorem small_angle_rate (α : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    volume (smallAngles α s) ≤ ENNReal.ofReal (3 * π * s) := by
  let u : Point := (-Real.sin α, Real.cos α)
  let o : Point := (0,0)
  have hu : 1 ^ 2 ≤ sqDist u o := by
    simp [sqDist, u, o, Real.sin_sq_add_cos_sq]
  have he : smallAngles α s = angles u o (s/2) := by
    ext θ
    have ht : projection u θ - projection o θ = Real.sin (θ - α) := by
      simp only [projection, u, o, Real.sin_sub]
      ring
    simp only [smallAngles, angles, mem_inter_iff, mem_ofPred_eq, ht, mul_div_cancel₀ s
      (by norm_num : (2:ℝ) ≠ 0)]
  rw [he]
  apply (angle_rate (by positivity) zero_lt_one hu).trans_eq
  congr 1
  ring

/-- A line is exceptional if it passes near a given vertex v, or if
it meets the parent cell and makes a small angle with a given side.
The cell can be arbitrary and need only lie in a disk around x. -/
def exceptional (X : Set Point) (v : Point) (α R s : ℝ) : Set (ℝ × ℝ) :=
  {w | w.1 ∈ Icc 0 π ∧ (|projection v w.1 - w.2| ≤ R ∨
    (|Real.sin (w.1 - α)| ≤ s ∧ ∃ u ∈ X, projection u w.1 = w.2))}

theorem exceptional_birth_rate {X : Set Point} (v : Point) (α : ℝ) {R s : ℝ}
    (hR : 0 ≤ R) (hs : 0 ≤ s) (hd : 0 ≤ d) (hX : ∀ u ∈ X, sqDist x u ≤ d ^ 2) :
    volume (exceptional X v α R s) ≤ ENNReal.ofReal (2 * π * R + 6 * π * d * s) := by
  have hsub : exceptional X v α R s ⊆ restrictedHits v (Icc 0 π) R ∪
      restrictedHits x (smallAngles α s) d := by
    rintro w ⟨hθ,hv|⟨ha,u,hu,he⟩⟩
    · exact .inl ⟨hθ,hv⟩
    · exact .inr ⟨⟨hθ,ha⟩, he ▸ projection_lipschitz w.1 hd (hX u hu)⟩
  have hm : MeasurableSet (smallAngles α s) :=
    measurableSet_Icc.inter (measurableSet_le (by fun_prop) measurable_const)
  apply ((measure_mono hsub).trans (measure_union_le _ _)).trans
  rw [disk_hit_rate, restricted_rate x hm, ENNReal.ofReal_add (by positivity) (by positivity)]
  apply add_le_add le_rfl
  apply (mul_le_mul_right (small_angle_rate α hs) _).trans_eq
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

#print axioms restricted_rate
#print axioms disk_hit_rate
#print axioms small_angle_rate
#print axioms exceptional_birth_rate

/-- Sum over an arbitrary enumeration of n old sides and n vertices. -/
theorem all_exceptional_rate {X : Set Point} {n : ℕ} (v : Fin n → Point)
    (α : Fin n → ℝ) {R s : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hX : ∀ u ∈ X, sqDist x u ≤ d ^ 2) :
    volume (⋃ i, exceptional X (v i) (α i) R s) ≤
      (n : ℝ≥0∞) * ENNReal.ofReal (2 * π * R + 6 * π * d * s) := by
  apply (measure_iUnion_fintype_le volume _).trans
  apply (Finset.sum_le_sum fun i _ =>
    exceptional_birth_rate (v i) (α i) hR hs hd hX).trans_eq
  simp [nsmul_eq_mul]

#print axioms all_exceptional_rate
end RandomChords.JointHits
