import Rope
import Mathlib.Topology.Baire.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
open scoped BigOperators RealInnerProductSpace
open OMA.S_mo_364543 Set Filter MeasureTheory
namespace RopeResearch

section Graph
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
variable (s t : I → V)

def delta (x : V → E) (e : I) : E := x (t e) - x (s e)

noncomputable def lengthAt (x : V → E) : ℝ := ∑ e, ‖delta s t x e‖

noncomputable def work (x y : V → E) : ℝ :=
  ∑ e, inner ℝ (direction (x (s e)) (x (t e))) (delta s t y e)

noncomputable def loadAt (x : V → E) (v : V) : E :=
  ∑ e, ((if t e = v then direction (x (s e)) (x (t e)) else 0) -
        (if s e = v then direction (x (s e)) (x (t e)) else 0))

theorem virtual_work (x y : V → E) :
    (∑ v, inner ℝ (loadAt s t x v) (y v)) = work s t x y := by
  classical
  simp only [loadAt, sum_inner, inner_sub_left, work, delta, inner_sub_right]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_sub_distrib]
  have one (u : V) (d : E) : (∑ v, inner ℝ (if u = v then d else 0) (y v)) = inner ℝ d (y u) := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [one,one]

omit [Fintype V] [DecidableEq V] in
theorem self_work (x : V → E) : work s t x x = lengthAt s t x := by
  apply Finset.sum_congr rfl
  intro e _
  dsimp [delta, direction]
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  by_cases h : ‖x (t e) - x (s e)‖ = 0
  · simp [h]
  · field_simp

omit [Fintype V] [DecidableEq V] in
theorem work_le_length (x y : V → E) : work s t x y ≤ lengthAt s t y := by
  apply Finset.sum_le_sum
  intro e _
  refine (real_inner_le_norm _ _).trans ?_
  dsimp [direction]
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  by_cases h : ‖x (t e) - x (s e)‖ = 0
  · simp [h]
  · simp [h]

/-- The physical placement minimizes total length when the nonzero-load vertices stay fixed. -/
theorem minimizes_with_fixed_loads (x y : V → E)
    (fixed : ∀ v, loadAt s t x v ≠ 0 → y v = x v) :
    lengthAt s t x ≤ lengthAt s t y := by
  rw [← self_work s t x, ← virtual_work]
  calc
    _ = ∑ v, inner ℝ (loadAt s t x v) (y v) := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : loadAt s t x v = 0
      · simp [h]
      · rw [fixed v h]
    _ = _ := virtual_work s t x y
    _ ≤ _ := work_le_length s t x y
end Graph

/-- At a dense set of placements each equality with a continuous competing infimum is locally persistent. -/
theorem dense_stability {X K : Type*} [TopologicalSpace X] [BaireSpace X] [Countable K]
    (L : X → ℝ) (m : K → X → ℝ) (hL : Continuous L) (hm : ∀ i, Continuous (m i)) :
    Dense {x | ∀ i, L x = m i x → ∀ᶠ y in nhds x, L y = m i y} := by
  let Z := fun i => {x | L x = m i x}
  have hZ : ∀ i, IsClosed (Z i) := fun i => isClosed_eq hL (hm i)
  have hD : Dense (⋂ i, (frontier (Z i))ᶜ) := by
    apply dense_iInter_of_isOpen (fun i => isClosed_frontier.isOpen_compl)
    intro i
    rw [dense_iff_closure_eq, closure_compl, interior_frontier (hZ i), compl_empty]
  apply hD.mono
  intro x hx i he
  have hn := mem_iInter.mp hx i
  have hi : x ∈ interior (Z i) := by
    by_contra hn'
    exact hn ((hZ i).frontier_eq.symm ▸ ⟨he,hn'⟩)
  exact mem_interior_iff_mem_nhds.mp hi

/-- If conjugate distortions have equal mean energy and one dominates throughout,
the two energies agree at every rotation. -/
theorem equal_on_rotations {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] {μ : Measure G} [μ.IsOpenPosMeasure]
    {a b : G → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hai : Integrable a μ) (hbi : Integrable b μ) (hle : ∀ g, a g ≤ b g)
    (hmeans : ∫ g, a g ∂μ = ∫ g, b g ∂μ) : a = b := by
  funext g
  by_contra hn
  have hpos : 0 < ∫ z, (b - a) z ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero (hb.sub ha) (hbi.sub hai)
      (fun z => sub_nonneg.mpr (hle z)) (sub_ne_zero.mpr (Ne.symm hn))
  simpa [Pi.sub_apply, integral_sub hbi hai, hmeans] using hpos

#print axioms minimizes_with_fixed_loads
#print axioms dense_stability
#print axioms equal_on_rotations
end RopeResearch
