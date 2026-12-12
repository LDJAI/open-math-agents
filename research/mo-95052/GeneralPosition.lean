import Model

/-!
# General position for the marked lines

A statistic of the first n draws is independent of draw n (zero-based).
We use this and Fubini to exclude incidences with every previous vertex and
parallelisms with every previous supporting line, simultaneously for all
finite histories. This includes the four original walls.
-/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped Real

namespace RandomChords.Model

variable {n : ℕ}

/-- The next draw is independent of every measurable statistic of the past. -/
theorem indep_past {α : Type*} [MeasurableSpace α] {f : Sample → α} (hf : Measurable f)
    (past : ∀ ω ω' : Sample, (∀ j < n, ω j = ω' j) → f ω = f ω') :
    IndepFun f (fun ω => ω n) law := by
  let fill (x : ↥(Finset.range n) → Draw) : Sample :=
    fun j => if h : j ∈ Finset.range n then x ⟨j, h⟩ else default
  have hm : Measurable fill := by
    apply measurable_pi_iff.mpr
    intro j
    unfold fill
    by_cases hj : j ∈ Finset.range n
    · simp only [dif_pos hj]
      exact measurable_pi_apply _
    · simp only [dif_neg hj]
      exact measurable_const
  have he : (f ∘ fill) ∘ (fun (ω : Sample) (i : ↥(Finset.range n)) => ω i.val) = f := by
    ext1 ω
    apply past
    intro j hj
    simp [fill, hj]
  have h := independent.indepFun_finset (Finset.range n) {n} (by simp)
    (fun i => measurable_pi_apply i)
  let last : (↥({n} : Finset ℕ) → Draw) → Draw := fun x => x ⟨n, by simp⟩
  have hl : Measurable last := measurable_pi_apply _
  have hi := h.comp (hf.comp hm) hl
  rw [he] at hi
  exact hi

/-- Conditional avoidance when every fixed value of the past statistic
gives an exceptional set of line parameters of Lebesgue measure zero. -/
theorem ae_past_line {α : Type*} [MeasurableSpace α] {f : Sample → α} (hf : Measurable f)
    (past : ∀ ω ω' : Sample, (∀ j < n, ω j = ω' j) → f ω = f ω')
    (p : α → ℝ × ℝ → Prop)
    (hp : MeasurableSet {z : α × (ℝ × ℝ) | p z.1 z.2})
    (h : ∀ x, ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), p x z) :
    ∀ᵐ ω ∂law, p (f ω) (ω n).1 := by
  let q (x : α × Draw) := p x.1 x.2.1
  have hq : MeasurableSet {x | q x} :=
    (show Measurable (fun x : α × Draw => (x.1, x.2.1)) by fun_prop) hp
  have g : Measurable (fun ω : Sample => ω n) := measurable_pi_apply n
  apply ae_of_ae_map (p := q) (hf.prodMk g).aemeasurable
  rw [(indep_past hf past).map_prod_eq_prod_map_map hf.aemeasurable g.aemeasurable, marginal]
  apply (Measure.ae_prod_iff_ae_ae hq).mpr
  refine Filter.Eventually.of_forall fun x => ?_
  have hx : ∀ᵐ z ∂lineLaw, p x z :=
    (cond_absolutelyContinuous (μ := volume) (s := hitsSquare)).ae_le (h x)
  have hm : MeasurableSet {y : Draw | p x y.1} :=
    (show Measurable (fun y : Draw => (x, y.1)) by fun_prop) hp
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  exact hx.mono fun _ hz => Filter.Eventually.of_forall fun _ => hz

/-- A line in normal coordinates as an unoriented support. -/
def support (d : Draw) : Plane := (Real.cos d.1.1, Real.sin d.1.1, d.1.2)

theorem ae_avoid_point {f : Sample → Point} (hf : Measurable f)
    (past : ∀ ω ω' : Sample, (∀ j < n, ω j = ω' j) → f ω = f ω') :
    ∀ᵐ ω ∂law, slack (support (ω n)) (f ω) ≠ 0 := by
  let p (x : Point) (z : ℝ × ℝ) :=
    z.2 - (Real.cos z.1 * x.1 + Real.sin z.1 * x.2) ≠ 0
  apply ae_past_line hf past p
  · unfold p
    exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl
  intro x
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · refine Filter.Eventually.of_forall fun θ => ?_
    simp [p, ae_iff, sub_eq_zero]
  · unfold p
    exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl

theorem ae_avoid_angle {f : Sample → ℝ} (hf : Measurable f)
    (past : ∀ ω ω' : Sample, (∀ j < n, ω j = ω' j) → f ω = f ω') :
    ∀ᵐ ω ∂law, Real.sin ((ω n).1.1 - f ω) ≠ 0 := by
  let p (a : ℝ) (z : ℝ × ℝ) := Real.sin (z.1 - a) ≠ 0
  apply ae_past_line hf past p
  · unfold p
    exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl
  intro a
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · filter_upwards [(countable_range (fun k : ℤ => k * π + a)).ae_notMem volume] with θ hθ
    refine Filter.Eventually.of_forall fun s hs => hθ ?_
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
    exact ⟨k, by linarith⟩
  · unfold p
    exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl

theorem plane_past (σ : Address n) (i : Index n) (ω ω' : Sample)
    (h : ∀ j < n, ω j = ω' j) : plane σ i ω = plane σ i ω' := by
  cases i with
  | inl => rfl
  | inr j => simp [plane, h _ j.isLt]

theorem ae_avoid_vertices :
    ∀ᵐ ω ∂law, ∀ n (σ : Address n) (a : Pair n),
      slack (support (ω n)) (vertex σ a ω) ≠ 0 := by
  refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun σ => ae_all_iff.mpr fun a => ?_
  apply ae_avoid_point (measurable_vertex σ a)
  intro ω ω' h
  unfold vertex
  rw [plane_past σ a.1 _ _ h, plane_past σ a.2 _ _ h]

theorem ae_avoid_parallel :
    ∀ᵐ ω ∂law, ∀ n (σ : Address n) (i : Index n),
      det (support (ω n)) (plane σ i ω) ≠ 0 := by
  refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun σ => ae_all_iff.mpr fun i => ?_
  cases i with
  | inl j =>
    have hx := ae_avoid_angle (n := n) (f := fun _ => 0) measurable_const (fun _ _ _ => rfl)
    have hy := ae_avoid_angle (n := n) (f := fun _ => π / 2) measurable_const (fun _ _ _ => rfl)
    filter_upwards [hx, hy] with ω hx hy
    simp [Real.sin_sub] at hx hy
    fin_cases j <;> simp [det, support, plane, hx, hy]
  | inr j =>
    have hm : Measurable (fun ω : Sample => (ω j.val).1.1) := by fun_prop
    have h := ae_avoid_angle (n := n) hm (fun _ _ h => by rw [h j.val j.isLt])
    filter_upwards [h] with ω h
    rw [Real.sin_sub] at h
    unfold det support plane
    dsimp only
    split <;> intro he <;> exact h (by linarith)

theorem ae_hitsSquare : ∀ᵐ ω ∂law, ∀ n, (ω n).1 ∈ hitsSquare := by
  refine ae_all_iff.mpr fun n => ?_
  have hm : Measurable (fun ω : Sample => ω n) := measurable_pi_apply n
  apply ae_of_ae_map (p := fun d : Draw => d.1 ∈ hitsSquare) hm.aemeasurable
  rw [marginal]
  apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_hitsSquare)).mpr
  have h : ∀ᵐ z ∂lineLaw, z ∈ hitsSquare := ae_cond_mem measurableSet_hitsSquare
  exact h.mono fun _ hz => Filter.Eventually.of_forall fun _ => hz

/-- Every line hits the square. At every draw it avoids the previous pair
intersections and is transverse to all previous supports, including the walls. -/
def generalPosition (ω : Sample) : Prop :=
  ∀ n, (ω n).1 ∈ hitsSquare ∧
    (∀ (σ : Address n) (a : Pair n), slack (support (ω n)) (vertex σ a ω) ≠ 0) ∧
    (∀ (σ : Address n) (i : Index n), det (support (ω n)) (plane σ i ω) ≠ 0)

theorem ae_generalPosition : ∀ᵐ ω ∂law, generalPosition ω := by
  filter_upwards [ae_hitsSquare, ae_avoid_vertices, ae_avoid_parallel] with ω hq hv hp
  exact fun n => ⟨hq n, hv n, hp n⟩

#print axioms indep_past
#print axioms ae_past_line
#print axioms ae_avoid_vertices
#print axioms ae_avoid_parallel
#print axioms ae_generalPosition

end RandomChords.Model
