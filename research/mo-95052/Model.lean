import Mathlib

/-!
# Randomly colored chords of the square, MathOverflow 95052 (Christian Hirsch)

A draw consists of one line in normal coordinates and one fair bit shared by
every cell it cuts. An address specifies the retained closed half-plane on
each draw. We require a full-dimensional polygon and at least four distinct
boundary color changes after *every* prefix, so a discarded cell cannot revive.

The switch convention uses transverse intersections of differently colored
supporting lines. In general position these are exactly the boundary color
changes. The formula below specifies the event on degenerate inputs as well.
-/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Real

namespace RandomChords.Model

abbrev Point := ℝ × ℝ
abbrev Draw := (ℝ × ℝ) × Bool
abbrev Sample := ℕ → Draw

/-- Support function of the centered side-one square in direction θ. -/
def radius (θ : ℝ) : ℝ := (|Real.cos θ| + |Real.sin θ|) / 2

/-- Normal coordinates (θ,s) of lines hitting the square. -/
def hitsSquare : Set (ℝ × ℝ) :=
  (Icc 0 π ×ˢ Icc (-1) 1) ∩ {z | |z.2| ≤ radius z.1}

/-- The condition on (θ,s) exactly expresses that there is a point in the
square on the line. In particular the auxiliary cutoff |s| ≤ 1 loses no hits. -/
theorem hitsSquare_iff (θ s : ℝ) :
    (θ,s) ∈ hitsSquare ↔ θ ∈ Icc 0 π ∧ ∃ p : Point, |p.1| ≤ 1 / 2 ∧ |p.2| ≤ 1 / 2 ∧
      Real.cos θ * p.1 + Real.sin θ * p.2 = s := by
  constructor
  · rintro ⟨⟨hθ, _⟩, hs⟩
    change |s| ≤ radius θ at hs
    refine ⟨hθ, ?_⟩
    by_cases hz : radius θ = 0
    · rw [hz, abs_nonpos_iff] at hs
      exact ⟨(0, 0), by simp, by simp, by simp [hs]⟩
    have hr : 0 < radius θ := lt_of_le_of_ne (by unfold radius; positivity) (Ne.symm hz)
    let t := s / radius θ
    have ht : |t| ≤ 1 := by
      unfold t
      rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, one_mul]
      exact hs
    let f (x : ℝ) := if 0 ≤ x then t / 2 else -(t / 2)
    have hf (x : ℝ) : |f x| ≤ 1 / 2 := by
      unfold f
      split <;> simpa [abs_div] using (div_le_div_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 2))
    have hg (x : ℝ) : x * f x = |x| * (t / 2) := by
      unfold f
      split
      · rw [abs_of_nonneg (by assumption)]
      · rw [abs_of_neg (by linarith)]
        ring
    refine ⟨(f (Real.cos θ), f (Real.sin θ)), hf _, hf _, ?_⟩
    dsimp only
    rw [hg, hg, ← add_mul]
    calc
      _ = radius θ * t := by unfold radius; ring
      _ = s := mul_div_cancel₀ _ hz
  · rintro ⟨hθ, p, hx, hy, rfl⟩
    have h : |Real.cos θ * p.1 + Real.sin θ * p.2| ≤ radius θ := by
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul]
      unfold radius
      linarith [mul_le_mul_of_nonneg_left hx (abs_nonneg (Real.cos θ)),
        mul_le_mul_of_nonneg_left hy (abs_nonneg (Real.sin θ))]
    have h1 : radius θ ≤ 1 := by
      unfold radius
      linarith [Real.abs_cos_le_one θ, Real.abs_sin_le_one θ]
    exact ⟨⟨hθ, abs_le.mp (h.trans h1)⟩, h⟩

theorem measurableSet_hitsSquare : MeasurableSet hitsSquare := by
  unfold hitsSquare radius
  exact (measurableSet_Icc.prod measurableSet_Icc).inter
    (measurableSet_le (by fun_prop) (by fun_prop))

theorem volume_hitsSquare_pos : 0 < volume hitsSquare := by
  let U : Set (ℝ × ℝ) := (Ioo 0 π ×ˢ Ioo (-1) 1) ∩ {z | |z.2| < radius z.1}
  have hu : IsOpen U := by
    unfold U radius
    exact (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt (by fun_prop) (by fun_prop))
  have hn : U.Nonempty := by
    refine ⟨(π / 2, 0), ⟨⟨by dsimp; positivity, by dsimp; linarith [Real.pi_pos]⟩,
      by norm_num⟩, ?_⟩
    norm_num [radius]
  apply (hu.measure_pos volume hn).trans_le
  exact measure_mono (fun z hz => ⟨⟨Ioo_subset_Icc_self hz.1.1,
    Ioo_subset_Icc_self hz.1.2⟩, (show |z.2| < radius z.1 from hz.2).le⟩)

theorem volume_hitsSquare_ne_top : volume hitsSquare ≠ ∞ :=
  ne_top_of_le_ne_top (isCompact_Icc.prod isCompact_Icc).measure_ne_top
    (measure_mono inter_subset_left)

/-- Lebesgue measure dθ ds conditioned on a hit. Normalizing the uniform
rectangle law before conditioning would cancel in the same ratio. -/
def lineLaw : Measure (ℝ × ℝ) := cond volume hitsSquare

instance : IsProbabilityMeasure lineLaw :=
  cond_isProbabilityMeasure_of_finite volume_hitsSquare_pos.ne' volume_hitsSquare_ne_top

/-- The whole line is black for true, white for false. -/
def colorLaw : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

instance : IsProbabilityMeasure colorLaw := by unfold colorLaw; infer_instance

theorem colorLaw_fair (b : Bool) : colorLaw.real {b} = 1 / 2 := by
  classical
  unfold colorLaw
  rw [bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  cases b <;> norm_num [unitInterval.symm]

def drawLaw : Measure Draw := lineLaw.prod colorLaw

instance : IsProbabilityMeasure drawLaw := by unfold drawLaw; infer_instance

/-- One global sequence indexed from zero. -/
def law : Measure Sample := Measure.infinitePi (fun _ : ℕ => drawLaw)

instance : IsProbabilityMeasure law := by unfold law; infer_instance

theorem marginal (i : ℕ) : law.map (fun ω => ω i) = drawLaw :=
  Measure.infinitePi_map_eval (fun _ : ℕ => drawLaw) i

theorem independent : iIndepFun (fun (i : ℕ) (ω : Sample) => ω i) law :=
  iIndepFun_infinitePi (P := fun _ : ℕ => drawLaw) (X := fun _ x => x) (by fun_prop)

/-- A triple (a,b,c) represents a x + b y ≤ c. -/
abbrev Plane := ℝ × ℝ × ℝ
abbrev Index (n : ℕ) := Fin 4 ⊕ Fin n
abbrev Address (n : ℕ) := Fin n → Bool
abbrev Pair (n : ℕ) := Index n × Index n

variable {n : ℕ}

/-- The four permanent walls, then oriented inequalities for the first n cuts. -/
def plane (σ : Address n) (i : Index n) (ω : Sample) : Plane :=
  match i with
  | .inl j => ![(1, 0, 1/2), (-1, 0, 1/2), (0, 1, 1/2), (0, -1, 1/2)] j
  | .inr j =>
    let t : ℝ := if σ j then 1 else -1
    let z := (ω j.val).1
    (t * Real.cos z.1, t * Real.sin z.1, t * z.2)

/-- Vertical sides are white, horizontal sides black. -/
def color (i : Index n) (ω : Sample) : Bool :=
  match i with
  | .inl j => ![false, false, true, true] j
  | .inr j => (ω j.val).2

def slack (l : Plane) (p : Point) : ℝ := l.2.2 - (l.1 * p.1 + l.2.1 * p.2)

def det (l r : Plane) : ℝ := l.1 * r.2.1 - l.2.1 * r.1

/-- Cramer's rule, used only at nonzero determinant. -/
def cross (l r : Plane) : Point :=
  ((l.2.2 * r.2.1 - l.2.1 * r.2.2) / det l r,
   (l.1 * r.2.2 - l.2.2 * r.1) / det l r)

theorem cross_on_both (l r : Plane) (h : det l r ≠ 0) :
    slack l (cross l r) = 0 ∧ slack r (cross l r) = 0 := by
  unfold slack cross
  dsimp only
  constructor <;> field_simp <;> unfold det <;> ring

def vertex (σ : Address n) (a : Pair n) (ω : Sample) : Point :=
  cross (plane σ a.1 ω) (plane σ a.2 ω)

def isSwitch (σ : Address n) (a : Pair n) (ω : Sample) : Prop :=
  color a.1 ω ≠ color a.2 ω ∧
  det (plane σ a.1 ω) (plane σ a.2 ω) ≠ 0 ∧
  ∀ i, 0 ≤ slack (plane σ i ω) (vertex σ a ω)

def switches (σ : Address n) (ω : Sample) : Set Point :=
  (fun a => vertex σ a ω) '' {a | isSwitch σ a ω}

theorem finite_switches (σ : Address n) (ω : Sample) : (switches σ ω).Finite :=
  (Set.toFinite _).image _

/-- Strict inequalities rule out empty cells and lower-dimensional remnants. -/
def live (σ : Address n) (ω : Sample) : Prop :=
  (∃ p : Point, ∀ i, 0 < slack (plane σ i ω) p) ∧ 4 ≤ (switches σ ω).ncard

/-- Survival through n draws requires one address with all prefixes live. -/
def survives (n : ℕ) : Set Sample :=
  {ω | ∃ σ : Address n, ∀ k (h : k ≤ n), live (σ ∘ Fin.castLE h) ω}

def terminatesAS : Prop := ∀ᵐ ω ∂law, ∃ n, ω ∉ survives n

theorem survives_antitone : Antitone survives := by
  intro m n h ω hw
  obtain ⟨σ, hσ⟩ := hw
  exact ⟨σ ∘ Fin.castLE h, fun k hk => hσ k (hk.trans h)⟩

theorem four_switches_iff (σ : Address n) (ω : Sample) :
    4 ≤ (switches σ ω).ncard ↔
      ∃ a : Fin 4 → Pair n, (∀ i, isSwitch σ (a i) ω) ∧
        ∀ i j, i ≠ j → vertex σ (a i) ω ≠ vertex σ (a j) ω := by
  classical
  let := (finite_switches σ ω).fintype
  rw [← Set.fintypeCard_eq_ncard, ← Fintype.card_fin 4,
    ← Function.Embedding.nonempty_iff_card_le]
  constructor
  · rintro ⟨f⟩
    have h : ∀ i, ∃ a, isSwitch σ a ω ∧ vertex σ a ω = (f i).val :=
      fun i => (f i).property
    choose a ha he using h
    refine ⟨a, ha, fun i j hij h' => hij (f.injective (Subtype.ext ?_))⟩
    exact (he i).symm.trans (h'.trans (he j))
  · rintro ⟨a, ha, hd⟩
    refine ⟨⟨fun i => ⟨vertex σ (a i) ω, a i, ha i, rfl⟩, ?_⟩⟩
    exact fun i j e => by_contra fun h => hd i j h (congrArg Subtype.val e)

theorem survives_zero : survives 0 = univ := by
  apply eq_univ_of_forall
  intro ω
  refine ⟨fun _ => false, ?_⟩
  intro k hk
  obtain rfl := Nat.eq_zero_of_le_zero hk
  refine ⟨⟨(0, 0), ?_⟩, (four_switches_iff _ _).mpr ?_⟩
  · rintro (j|j)
    · fin_cases j <;> norm_num [slack, plane]
    · exact Fin.elim0 j
  · let a : Fin 4 → Pair 0 :=
      ![(.inl 0, .inl ⟨2, by decide⟩), (.inl 0, .inl ⟨3, by decide⟩),
        (.inl 1, .inl ⟨2, by decide⟩), (.inl 1, .inl ⟨3, by decide⟩)]
    refine ⟨a, fun i => ?_, fun i j => ?_⟩
    · fin_cases i <;>
        refine ⟨by norm_num [a, color], by norm_num [det, plane, a], ?_⟩ <;> rintro (j|j)
      all_goals first | exact Fin.elim0 j | fin_cases j <;>
        norm_num [a, slack, vertex, cross, det, plane]
    · fin_cases i <;> fin_cases j <;> norm_num [a, vertex, cross, det, plane]

@[fun_prop]
theorem continuous_plane (σ : Address n) (i : Index n) :
    Continuous (plane σ i) := by
  cases i <;> unfold plane <;> dsimp <;> fun_prop

@[fun_prop]
theorem measurable_plane (σ : Address n) (i : Index n) :
    Measurable (plane σ i) := (continuous_plane σ i).measurable

@[fun_prop]
theorem measurable_color (i : Index n) : Measurable (color i) := by
  cases i <;> unfold color <;> dsimp <;> fun_prop

@[fun_prop]
theorem measurable_vertex (σ : Address n) (a : Pair n) :
    Measurable (vertex σ a) := by
  unfold vertex cross det
  fun_prop

theorem measurableSet_isSwitch (σ : Address n) (a : Pair n) :
    MeasurableSet {ω | isSwitch σ a ω} := by
  unfold isSwitch
  rw [ofPred_and, ofPred_and, ofPred_forall]
  refine MeasurableSet.inter (measurableSet_eq_fun (measurable_color a.1)
    (measurable_color a.2)).compl (MeasurableSet.inter ?_ (MeasurableSet.iInter fun i => ?_))
  · unfold det
    exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl
  · unfold slack vertex cross det
    exact measurableSet_le measurable_const (by fun_prop)

theorem measurableSet_live (σ : Address n) : MeasurableSet {ω | live σ ω} := by
  unfold live
  rw [ofPred_and]
  refine MeasurableSet.inter (IsOpen.measurableSet ?_) ?_
  · rw [ofPred_exists]
    refine isOpen_iUnion fun p => ?_
    rw [ofPred_forall]
    refine isOpen_iInter_of_finite fun i => ?_
    unfold slack
    exact isOpen_lt continuous_const (by fun_prop)
  · simp_rw [four_switches_iff]
    rw [ofPred_exists]
    refine MeasurableSet.iUnion fun a => ?_
    rw [ofPred_and, ofPred_forall, ofPred_forall]
    refine MeasurableSet.inter (MeasurableSet.iInter fun i => measurableSet_isSwitch σ (a i))
      (MeasurableSet.iInter fun i => ?_)
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun j => ?_
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun _ => (measurableSet_eq_fun (measurable_vertex σ (a i))
      (measurable_vertex σ (a j))).compl

theorem measurableSet_survives (n : ℕ) : MeasurableSet (survives n) := by
  unfold survives
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun σ => ?_
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun k => ?_
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun h => measurableSet_live (σ ∘ Fin.castLE h)

theorem survival_probability :
    law (⋂ n, survives n) = ⨅ n, law (survives n) :=
  survives_antitone.measure_iInter (fun n => (measurableSet_survives n).nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩

theorem terminatesAS_iff : terminatesAS ↔ law (⋂ n, survives n) = 0 := by
  unfold terminatesAS
  rw [ae_iff]
  simp only [not_exists, not_not, ofPred_forall]
  rfl

theorem not_terminatesAS_of_positive (h : 0 < law (⋂ n, survives n)) : ¬ terminatesAS :=
  fun he => h.ne' (terminatesAS_iff.mp he)

theorem not_terminatesAS_of_uniform {c : ℝ} (hc : 0 < c)
    (h : ∀ n, c ≤ law.real (survives n)) : ¬ terminatesAS := by
  apply not_terminatesAS_of_positive
  rw [survival_probability]
  apply (ENNReal.ofReal_pos.mpr hc).trans_le
  refine le_iInf fun n => ?_
  exact (ENNReal.ofReal_le_ofReal (h n)).trans_eq (ofReal_measureReal (measure_ne_top _ _))

#print axioms hitsSquare_iff
#print axioms colorLaw_fair
#print axioms survives_zero
#print axioms marginal
#print axioms independent
#print axioms cross_on_both
#print axioms four_switches_iff
#print axioms measurableSet_survives
#print axioms survival_probability
#print axioms not_terminatesAS_of_uniform

end RandomChords.Model
