import OMAStatements.S_mo_364543
import Mathlib.Topology.Baire.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Convex.Combination

/-! Full proof of Hernández’s dense-set Question′. Credit: LDJAI. -/

section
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

end RopeResearch
end

section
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

end RopeResearch
end

section
namespace RopeResearch
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- The oriented endpoint charge of intervals with left and right endpoints l and r. -/
noncomputable def charge (l r : I → ℝ) (z : ℝ) : ℤ :=
  ∑ i, ((if r i = z then (1:ℤ) else 0) - (if l i = z then 1 else 0))

noncomputable def crossingCount (l r : I → ℝ) (x : ℝ) : ℤ :=
  ∑ i, if l i ≤ x ∧ x < r i then 1 else 0

private theorem sum_through (s : Finset ℝ) (x p : ℝ) (hp : p ∈ s) :
    (∑ z ∈ s, if z ≤ x then (if p = z then (1 : ℤ) else 0) else 0) =
    if p ≤ x then 1 else 0 := by
  classical
  rw [Finset.sum_eq_single p]
  · simp
  · intro z _ hz
    simp [Ne.symm hz]
  · simp [hp]

/-- The number of strands crossing a cut is minus the total charge up to the cut. -/
theorem cut_identity (l r : I → ℝ) (h : ∀ i, l i ≤ r i)
    (s : Finset ℝ) (hl : ∀ i, l i ∈ s) (hr : ∀ i, r i ∈ s) (x : ℝ) :
    (∑ z ∈ s, if z ≤ x then charge l r z else 0) = -crossingCount l r x := by
  classical
  unfold charge crossingCount
  simp only [← Finset.sum_neg_distrib]
  have e (z : ℝ) :
      (if z ≤ x then ∑ i, ((if r i = z then (1:ℤ) else 0) - (if l i = z then 1 else 0)) else 0) =
       ∑ i, ((if z ≤ x then (if r i = z then 1 else 0) else 0) - (if z ≤ x then (if l i = z then 1 else 0) else 0)) := by
    by_cases hz : z ≤ x <;> simp [hz]
  simp_rw [e]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_sub_distrib, sum_through s x (r i) (hr i), sum_through s x (l i) (hl i)]
  have := h i
  by_cases hrx : r i ≤ x
  · simp [hrx, le_trans (h i) hrx, not_lt.mpr hrx]
  · by_cases hlx : l i ≤ x <;> simp [hrx, hlx, lt_of_not_ge hrx]

theorem count_eq_of_charge_eq (l r : I → ℝ) (l' r' : J → ℝ)
    (h : ∀ i, l i ≤ r i) (h' : ∀ j, l' j ≤ r' j) (he : charge l r = charge l' r') :
    crossingCount l r = crossingCount l' r' := by
  classical
  let s := univ.image l ∪ univ.image r ∪ univ.image l' ∪ univ.image r'
  funext x
  have h₁ := cut_identity l r h s (fun i => by simp [s]) (fun i => by simp [s]) x
  have h₂ := cut_identity l' r' h' s (fun i => by simp [s]) (fun i => by simp [s]) x
  rw [he] at h₁
  omega

end RopeResearch
end

section
open OMA.S_mo_364543 MeasureTheory Set
namespace RopeResearch

noncomputable def weight (z : E) : ℝ := max (1 - ‖z‖) 0
private theorem weight_cont : Continuous weight := (continuous_const.sub continuous_norm).max continuous_const

/-- Isometries of Euclidean volume make the mean response independent of the unit direction. -/
theorem radial_mean (F : ℝ → ℝ) {u v : E} (h : ‖u‖ = ‖v‖) :
    (∫ z : E, weight z * F (inner ℝ z u)) = ∫ z : E, weight z * F (inner ℝ z v) := by
  let R := (ℝ ∙ (u - v))ᗮ.reflection
  have hu : R u = v := Submodule.reflection_sub h
  let g := fun z : E => weight z * F (inner ℝ z v)
  have he (z : E) : g (R z) = weight z * F (inner ℝ z u) := by
    simp only [g, weight, R.norm_map]
    rw [← hu, R.inner_map_map]
  simp_rw [← he]
  exact R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding g

private theorem weighted_integrable (F : ℝ → ℝ) (hF : Continuous F) (u : E) :
    Integrable (fun z : E => weight z * F (inner ℝ z u)) := by
  have hc : Continuous (fun z : E => weight z * F (inner ℝ z u)) :=
    weight_cont.mul (hF.comp (continuous_id.inner continuous_const))
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro' (isCompact_closedBall (0 : E) 1) Metric.isClosed_closedBall
  intro z hz
  have h : 1 < ‖z‖ := by simpa [Metric.mem_closedBall, not_le] using hz
  simp [weight, max_eq_right (by linarith : 1 - ‖z‖ ≤ 0)]

/-- An inequality for all axes in the unit ball must be equality when the two sets
of unit directions have the same total length. -/
theorem axis_average_rigidity {I J : Type} [Fintype I] [Fintype J]
    (u : I → E) (v : J → E) (a : I → ℝ) (b : J → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1)
    (F : ℝ → ℝ) (hF : Continuous F) (mass : ∑ i, a i = ∑ j, b j)
    (hle : ∀ z : E, ‖z‖ < 1 →
      (∑ i, a i * F (inner ℝ z (u i))) ≤ ∑ j, b j * F (inner ℝ z (v j))) :
    ∀ z : E, ‖z‖ < 1 → (∑ i, a i * F (inner ℝ z (u i))) = ∑ j, b j * F (inner ℝ z (v j)) := by
  let e : E := EuclideanSpace.single 0 (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  let score {K : Type} [Fintype K] (w : K → E) (c : K → ℝ) (z : E) :=
    ∑ i, c i * (weight z * F (inner ℝ z (w i)))
  have sc {K : Type} [Fintype K] (w : K → E) (c : K → ℝ) :
      Continuous (score w c) := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (weight_cont.mul (hF.comp (continuous_id.inner continuous_const)))
  have si {K : Type} [Fintype K] (w : K → E) (c : K → ℝ) :
      Integrable (score w c) := by
    exact integrable_finsetSum _ (fun i _ => (weighted_integrable F hF (w i)).const_mul (c i))
  have mean {K : Type} [Fintype K] (w : K → E) (c : K → ℝ) (hw : ∀ i, ‖w i‖ = 1) :
      (∫ z, score w c z) = (∑ i, c i) * (∫ z, weight z * F (inner ℝ z e)) := by
    unfold score
    rw [integral_finsetSum, Finset.sum_mul]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_const_mul, radial_mean F ((hw i).trans he.symm)]
    · exact fun i _ => (weighted_integrable F hF (w i)).const_mul (c i)
  have factor {K : Type} [Fintype K] (w : K → E) (c : K → ℝ) (z : E) :
      score w c z = weight z * (∑ i, c i * F (inner ℝ z (w i))) := by
    simp only [score, Finset.mul_sum, mul_left_comm]
  have eqs := equal_on_rotations (μ := volume) (sc u a) (sc v b) (si u a) (si v b)
    (fun z => by
      rw [factor, factor]
      by_cases h : ‖z‖ < 1
      · exact mul_le_mul_of_nonneg_left (hle z h) (le_max_right _ _)
      · simp [weight, max_eq_right (by linarith : 1 - ‖z‖ ≤ 0)])
    (by rw [mean u a hu, mean v b hv, mass])
  intro z hz
  have h := congrFun eqs z
  rw [factor, factor] at h
  exact mul_left_cancel₀ (ne_of_gt (lt_max_of_lt_left (sub_pos.mpr hz))) h

end RopeResearch
end

section
open OMA.S_mo_364543 Set Filter Topology
namespace RopeResearch

/-- A segment endpoint is either a marked original vertex or a free joint.
Repeated edges record multiple traversals. -/
abbrev Pattern (n : ℕ) := Σ m : ℕ, List ((Fin n ⊕ Fin m) × (Fin n ⊕ Fin m))

noncomputable def edgeLength {n m : ℕ} (p : (Fin n ⊕ Fin m) × (Fin n ⊕ Fin m))
    (x : Fin n → E) (y : Fin m → E) : ℝ :=
  dist (Sum.elim x y p.1) (Sum.elim x y p.2)

noncomputable def total {n : ℕ} (P : Pattern n) (x : Fin n → E) (y : Fin P.1 → E) : ℝ :=
  (P.2.map (fun p => edgeLength p x y)).sum

noncomputable def envelope {n : ℕ} (P : Pattern n) (x : Fin n → E) : ℝ :=
  ⨅ y : Fin P.1 → E, total P x y

private theorem endpoint_bound {n m : ℕ} (i : Fin n ⊕ Fin m)
    (x x' : Fin n → E) (y : Fin m → E) :
    dist (Sum.elim x y i) (Sum.elim x' y i) ≤ dist x x' := by
  cases i with
  | inl i => exact dist_le_pi_dist x x' i
  | inr i => simpa using (dist_nonneg : 0 ≤ dist x x')

private theorem total_bound {n : ℕ} (P : Pattern n) (x x' : Fin n → E) (y : Fin P.1 → E) :
    total P x y ≤ total P x' y + 2 * P.2.length * dist x x' := by
  rcases P with ⟨m,l⟩
  change (l.map (fun p => edgeLength p x y)).sum ≤ (l.map (fun p => edgeLength p x' y)).sum + _
  induction l with
  | nil => simp
  | cons a l ih =>
    have ht := dist_triangle4 (Sum.elim x y a.1) (Sum.elim x' y a.1)
      (Sum.elim x' y a.2) (Sum.elim x y a.2)
    have h₁ := endpoint_bound a.1 x x' y
    have h₂ := endpoint_bound a.2 x x' y
    rw [dist_comm (Sum.elim x' y a.2)] at ht
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    dsimp [edgeLength] at *
    linarith [ih y]

private theorem total_nonneg {n : ℕ} (P : Pattern n) (x : Fin n → E) (y : Fin P.1 → E) :
    0 ≤ total P x y := by
  unfold total
  apply List.sum_nonneg
  intro v hv
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
  exact dist_nonneg

theorem envelope_le {n : ℕ} (P : Pattern n) (x : Fin n → E) (y : Fin P.1 → E) :
    envelope P x ≤ total P x y := by
  exact ciInf_le ⟨0, by rintro _ ⟨y,rfl⟩; exact total_nonneg P x y⟩ y

theorem envelope_lipschitz {n : ℕ} (P : Pattern n) :
    LipschitzWith (2 * P.2.length) (envelope P) := by
  apply LipschitzWith.of_dist_le_mul
  have bound (x x' : Fin n → E) : envelope P x - 2 * P.2.length * dist x x' ≤ envelope P x' := by
    apply le_ciInf
    intro y
    linarith [envelope_le P x y, total_bound P x x' y]
  intro x x'
  have h₁ := bound x x'
  have h₂ := bound x' x
  rw [dist_comm x' x] at h₂
  rw [Real.dist_eq, abs_le]
  push_cast
  constructor <;> linarith

/-- The countable family consists of actual rope incidence patterns, with unrestricted free joints. -/
theorem stable_anchors (n : ℕ) (L : (Fin n → E) → ℝ) (hL : Continuous L) :
    Dense {x | ∀ P : Pattern n, L x = envelope P x →
      ∀ᶠ x' in 𝓝 x, L x' = envelope P x'} :=
  dense_stability L envelope hL (fun P => (envelope_lipschitz P).continuous)

end RopeResearch
end

section
open OMA.S_mo_364543 Set
namespace RopeResearch
noncomputable section
open Classical in
def edgeLoad (e : E × E) (z : E) : E :=
  ((if z = e.2 then (1 : ℝ) else 0) - (if z = e.1 then 1 else 0)) • direction e.1 e.2

open Classical in
def endpoints (l : List (E × E)) : Finset E := (l.map Prod.fst ++ l.map Prod.snd).toFinset

def edgeWork (e : E × E) (y : E → E) := inner ℝ (direction e.1 e.2) (y e.2 - y e.1)

private theorem sum_edgeLoad (e : E × E) (s : Finset E) (h₁ : e.1 ∈ s) (h₂ : e.2 ∈ s) (y : E → E) :
    ∑ z ∈ s, inner ℝ (edgeLoad e z) (y z) = edgeWork e y := by
  classical
  have dirac (p : E) (hp : p ∈ s) :
      (∑ z ∈ s, if z = p then inner ℝ (direction e.1 e.2) (y z) else 0)
        = inner ℝ (direction e.1 e.2) (y p) := by simp [hp]
  have each (z : E) : inner ℝ (edgeLoad e z) (y z) =
      (if z = e.2 then inner ℝ (direction e.1 e.2) (y z) else 0) -
      (if z = e.1 then inner ℝ (direction e.1 e.2) (y z) else 0) := by
    simp only [edgeLoad,real_inner_smul_left,sub_mul]
    split_ifs <;> ring
  simp_rw [each]
  rw [Finset.sum_sub_distrib, dirac e.2 h₂, dirac e.1 h₁, edgeWork, inner_sub_right]

theorem list_virtual_work (l : List (E × E)) (s : Finset E) (hs : endpoints l ⊆ s) (y : E → E) :
    (∑ z ∈ s, inner ℝ ((l.map (fun e => edgeLoad e z)).sum) (y z)) =
      (l.map (fun e => edgeWork e y)).sum := by
  classical
  induction l with
  | nil => simp
  | cons e l ih =>
    have ha : e.1 ∈ s := hs (by simp [endpoints])
    have hb : e.2 ∈ s := hs (by simp [endpoints])
    have hl : endpoints l ⊆ s := by
      intro z hz
      apply hs
      simp only [endpoints,List.mem_toFinset,List.mem_append,List.map_cons,List.mem_cons] at hz ⊢
      tauto
    simp only [List.map_cons, List.sum_cons, inner_add_left, Finset.sum_add_distrib]
    rw [sum_edgeLoad e s ha hb, ih hl]

def ropeLength (γ : List E) : ℝ := ((γ.zip γ.tail).map (fun e => ‖e.2-e.1‖)).sum

private theorem work_id (e : E × E) : edgeWork e id = ‖e.2-e.1‖ := by
  dsimp [edgeWork,direction]
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
  by_cases h : ‖e.2-e.1‖ = 0
  · simp [h]
  · field_simp

/-- Equality of the source's atomic loads determines the total physical length. -/
theorem length_eq_of_force_eq {γ η : List E} (h : force γ = force η) : ropeLength γ = ropeLength η := by
  classical
  let s := endpoints (γ.zip γ.tail) ∪ endpoints (η.zip η.tail)
  have vg := list_virtual_work (γ.zip γ.tail) s Finset.subset_union_left id
  have ve := list_virtual_work (η.zip η.tail) s Finset.subset_union_right id
  change (∑ z ∈ s, inner ℝ (force γ z) (id z)) = _ at vg
  change (∑ z ∈ s, inner ℝ (force η z) (id z)) = _ at ve
  rw [h] at vg
  simpa [ropeLength,work_id] using vg.symm.trans ve

def placedLength (l : List (E × E)) (y : E → E) : ℝ :=
  (l.map (fun e => ‖y e.2 - y e.1‖)).sum

private theorem work_le_placed (l : List (E × E)) (y : E → E) :
    (l.map (fun e => edgeWork e y)).sum ≤ placedLength l y := by
  induction l with
  | nil => simp [placedLength]
  | cons e l ih =>
    apply add_le_add _ ih
    apply (real_inner_le_norm _ _).trans
    by_cases h : ‖e.2-e.1‖ = 0
    · simp [direction,norm_smul,h]
    · simp [direction,norm_smul,h]

/-- The variational bound for actual source ropes, allowing all relocations of free joints. -/
theorem competitor_minimizes {γ η : List E} (h : force γ = force η)
    (y : E → E) (hy : ∀ z ∈ endpoints (γ.zip γ.tail), y z = z) :
    ropeLength γ ≤ placedLength (η.zip η.tail) y := by
  classical
  let s := endpoints (γ.zip γ.tail) ∪ endpoints (η.zip η.tail)
  have vg := list_virtual_work (γ.zip γ.tail) s Finset.subset_union_left y
  have ve := list_virtual_work (η.zip η.tail) s Finset.subset_union_right y
  change (∑ z ∈ s, inner ℝ (force γ z) (y z)) = _ at vg
  change (∑ z ∈ s, inner ℝ (force η z) (y z)) = _ at ve
  rw [h] at vg
  have hmap : ((γ.zip γ.tail).map (fun e => edgeWork e y)) =
      (γ.zip γ.tail).map (fun e => ‖e.2-e.1‖) := by
    apply List.map_congr_left
    intro e he
    have ha : e.1 ∈ endpoints (γ.zip γ.tail) := by
      simp only [endpoints,List.mem_toFinset,List.mem_append]
      exact Or.inl (List.mem_map_of_mem he)
    have hb : e.2 ∈ endpoints (γ.zip γ.tail) := by
      simp only [endpoints,List.mem_toFinset,List.mem_append]
      exact Or.inr (List.mem_map_of_mem he)
    simpa only [edgeWork, hy _ ha, hy _ hb, id_eq] using work_id e
  calc
    ropeLength γ = _ := congrArg List.sum hmap.symm
    _ = _ := vg.symm.trans ve
    _ ≤ _ := work_le_placed _ y

end
end RopeResearch
end

section
open OMA.S_mo_364543 Filter Topology
namespace RopeResearch
noncomputable section

private theorem deriv_edge (v d : E) (hv : v ≠ 0) :
    HasDerivAt (fun u : ℝ => ‖v + u • d‖) (inner ℝ (‖v‖⁻¹ • v) d) 0 := by
  have h : HasDerivAt (fun u : ℝ => v + u • d) d 0 := by
    have hd : HasDerivAt (fun u : ℝ => u • d) d 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const d)
    exact hd.const_add v
  have hh := h.norm_sq.sqrt (by simpa using hv)
  simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _)] at hh
  refine hh.congr_deriv ?_
  rw [real_inner_smul_left]
  field_simp [norm_ne_zero_iff.mpr hv]

def perturbedLength (l : List (E × E)) (y : E → E) (u : ℝ) : ℝ :=
  (l.map (fun e => ‖(e.2-e.1) + u • (y e.2-y e.1)‖)).sum

private theorem length_deriv (l : List (E × E)) (y : E → E)
    (hn : ∀ e ∈ l, e.2 ≠ e.1) :
    HasDerivAt (perturbedLength l y) ((l.map (fun e => edgeWork e y)).sum) 0 := by
  induction l with
  | nil => exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | cons e l ih =>
    exact (deriv_edge (e.2-e.1) (y e.2-y e.1) (sub_ne_zero.mpr (hn e (by simp)))).add
      (ih (fun a ha => hn a (by simp [ha])))

def nonzeroEdges (γ : List E) : Prop := ∀ e ∈ γ.zip γ.tail, e.2 ≠ e.1

/-- When two lengths touch and the competitor dominates under every joint variation,
their atomic force measures coincide. The variations may move just one joint. -/
theorem force_eq_of_touching {γ η : List E} (hg : nonzeroEdges γ) (he : nonzeroEdges η)
    (h0 : ropeLength γ = ropeLength η)
    (hlocal : ∀ y : E → E, ∀ᶠ u in 𝓝 (0 : ℝ),
      perturbedLength (γ.zip γ.tail) y u ≤ perturbedLength (η.zip η.tail) y u) :
    force γ = force η := by
  classical
  funext z
  let d := force γ z - force η z
  let y : E → E := fun v => if v = z then d else 0
  let s := insert z (endpoints (γ.zip γ.tail) ∪ endpoints (η.zip η.tail))
  have hs₁ : endpoints (γ.zip γ.tail) ⊆ s := fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  have hs₂ : endpoints (η.zip η.tail) ⊆ s := fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
  have ew (l : List E) (hs : endpoints (l.zip l.tail) ⊆ s) :
      (List.map (fun e => edgeWork e y) (l.zip l.tail)).sum = inner ℝ (force l z) d := by
    rw [← list_virtual_work _ s hs]
    change (∑ v ∈ s, inner ℝ (force l v) (if v = z then d else 0)) = _
    rw [Finset.sum_eq_single z]
    · simp
    · intro w _ hw
      simp [hw]
    · simp [s]
  have hp (l : List E) : perturbedLength (l.zip l.tail) y 0 = ropeLength l := by
    simp [perturbedLength, ropeLength]
  have hmin : IsLocalMin (fun u => perturbedLength (η.zip η.tail) y u -
      perturbedLength (γ.zip γ.tail) y u) 0 := by
    filter_upwards [hlocal y] with u hu
    simp only [hp,h0,sub_self]
    exact sub_nonneg.mpr hu
  have hh := hmin.hasDerivAt_eq_zero ((length_deriv _ y he).sub (length_deriv _ y hg))
  rw [ew η hs₂, ew γ hs₁] at hh
  have hz : inner ℝ d d = 0 := by
    change inner ℝ (force γ z - force η z) d = 0
    rw [inner_sub_left]; linarith
  exact sub_eq_zero.mp (show d = 0 from inner_self_eq_zero.mp hz)

end
end RopeResearch
end

section
open OMA.S_mo_364543 Filter Topology
namespace RopeResearch
noncomputable section

def stretch (u : E) (r : ℝ) (v : E) : E := v + ((r - 1) * inner ℝ v u) • u

theorem norm_stretch_sq {u : E} (hu : ‖u‖ = 1) (r : ℝ) (v : E) :
    ‖stretch u r v‖ ^ 2 = ‖v‖ ^ 2 + (r ^ 2 - 1) * inner ℝ v u ^ 2 := by
  rw [stretch, norm_add_sq_real, real_inner_smul_right, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
  ring

theorem axial_stretch {u : E} (hu : ‖u‖ = 1) (r : ℝ) (v : E) :
    inner ℝ (stretch u r v) u = r * inner ℝ v u := by
  rw [stretch, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
  ring

private theorem cosine_bound {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    inner ℝ v u ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have h := abs_real_inner_le_norm v u
  rw [hu, hv, mul_one, abs_le] at h
  exact ⟨sq_nonneg _,by nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ 1+inner ℝ v u by linarith [h.1])]⟩

private theorem unit_response {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {t : ℝ} (ht : t < 1) :
    inner ℝ (direction 0 (stretch u (Real.sqrt (1-t)) v)) u =
      Real.sqrt (1-t) * (inner ℝ v u * (1-t * inner ℝ v u ^ 2) ^ (-(1/2:ℝ))) := by
  have hs := norm_stretch_sq hu (Real.sqrt (1-t)) v
  rw [Real.sq_sqrt (by linarith), hv] at hs
  have hh : ‖stretch u (Real.sqrt (1-t)) v‖ ^ 2 = 1 - t * inner ℝ v u ^ 2 := by linarith
  have hx : 0 ≤ 1 - t * inner ℝ v u ^ 2 := hh ▸ sq_nonneg _
  have he : ‖stretch u (Real.sqrt (1-t)) v‖ = Real.sqrt (1-t * inner ℝ v u ^ 2) := by
    rw [← hh, Real.sqrt_sq (norm_nonneg _)]
  rw [direction, sub_zero, real_inner_smul_left, axial_stretch hu, he, Real.sqrt_eq_rpow, Real.rpow_neg hx]
  ring

/-- A vector force identity under all sufficiently small axial stretches gives the signed
force separately on each unoriented line direction through the given joint. -/
theorem recover_parallel_force {I : Type*} [Fintype I]
    (a : I → ℝ) (v : I → E) (u : E) (hu : ‖u‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (h : ∀ᶠ t : ℝ in 𝓝 0,
      ∑ i, a i • direction 0 (stretch u (Real.sqrt (1-t)) (v i)) = 0) :
    (∑ i, if inner ℝ (v i) u ^ 2 = 1 then a i * inner ℝ (v i) u else 0) = 0 := by
  apply isolate_axis (fun i => a i * inner ℝ (v i) u) (fun i => inner ℝ (v i) u ^ 2)
    (fun i => cosine_bound hu (hv i))
  filter_upwards [h,gt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht ht1
  have he := congrArg (fun w => inner ℝ w u) ht
  simp only [sum_inner, real_inner_smul_left, inner_zero_left] at he
  have hf (i : I) : a i * inner ℝ (direction 0 (stretch u (Real.sqrt (1-t)) (v i))) u =
      Real.sqrt (1-t) * (a i * inner ℝ (v i) u * (1-t * inner ℝ (v i) u ^ 2) ^ (-(1/2 : ℝ))) := by
    rw [unit_response hu (hv i) ht1]; ring
  simp_rw [hf] at he
  rw [← Finset.mul_sum] at he
  exact (mul_eq_zero.mp he).resolve_left (ne_of_gt (Real.sqrt_pos.mpr (by linarith)))

end
end RopeResearch
end

section
open OMA.S_mo_364543 Set Filter Topology
namespace RopeResearch
noncomputable section

def edges {α : Type*} (l : List α) := l.zip l.tail

private theorem edge_mem {l : List E} {p : E × E} (h : p ∈ edges l) :
    p.1 ∈ l ∧ p.2 ∈ l := by
  obtain ⟨h₁,h₂⟩ := List.of_mem_zip h
  exact ⟨h₁,List.mem_of_mem_tail h₂⟩

theorem placed_length_map (l : List E) (f : E → E) :
    ropeLength (l.map f) = placedLength (edges l) f := by
  simp [ropeLength,placedLength,edges,← List.map_tail, List.zip_map,List.map_map,Function.comp_def]

def polygonLength {n : ℕ} (x : Fin n → E) := ropeLength (List.ofFn x)

theorem polygonLength_continuous (n : ℕ) : Continuous (polygonLength (n := n)) := by
  let l := edges (List.finRange n)
  have h (k : List (Fin n × Fin n)) : Continuous (fun x : Fin n → E =>
      (k.map (fun p => ‖x p.2-x p.1‖)).sum) := by
    induction k with
    | nil => exact continuous_const
    | cons a k ih => exact ((continuous_apply a.2).sub (continuous_apply a.1)).norm.add ih
  convert h l using 1
  funext x
  have e : List.ofFn x = (List.finRange n).map x := by simp [List.finRange, List.map_ofFn, Function.comp_def]
  rw [polygonLength, ropeLength, e]
  simp [l,edges,← List.map_tail,List.zip_map,List.map_map,Function.comp_def]

private def baseFree (η : List E) (j : Fin (η.length+1)) : E := η[j.val]?.getD 0

private def encode {n : ℕ} (x : Fin n → E) (η : List E) (p : E) : Fin n ⊕ Fin (η.length+1) :=
  open Classical in
  if h : ∃ i, x i = p then .inl h.choose
  else if h : ∃ j : Fin η.length, η[j.val] = p then .inr h.choose.castSucc else .inr (Fin.last _)

private theorem encode_mark {n : ℕ} (x : Fin n → E) (η : List E) (i : Fin n) :
    ∀ y, Sum.elim x y (encode x η (x i)) = x i := by
  intro y
  have h : ∃ j, x j = x i := ⟨i,rfl⟩
  simp only [encode,dif_pos h,Sum.elim_inl]
  exact h.choose_spec

private theorem decode {n : ℕ} (x : Fin n → E) (η : List E) {p : E} (hp : p ∈ η) :
    Sum.elim x (baseFree η) (encode x η p) = p := by
  classical
  unfold encode
  split
  · rename_i h
    exact h.choose_spec
  · obtain ⟨j,hj,hp'⟩ := List.getElem_of_mem hp
    have h : ∃ j : Fin η.length, η[j.val] = p := ⟨⟨j,hj⟩,hp'⟩
    simp only [dif_pos h,Sum.elim_inr,baseFree,Fin.val_castSucc,List.getElem?_eq_getElem h.choose.isLt,Option.getD_some]
    exact h.choose_spec

private def pattern {n : ℕ} (x : Fin n → E) (η : List E) : Pattern n :=
  ⟨η.length+1, (edges η).map (Prod.map (encode x η) (encode x η))⟩

private theorem pattern_energy {n : ℕ} (x q : Fin n → E) (η : List E) (y : Fin (η.length+1) → E) :
    total (pattern x η) q y = placedLength (edges η) (Sum.elim q y ∘ encode x η) := by
  simp [total,pattern,edgeLength,placedLength,List.map_map,Function.comp_def,dist_eq_norm, norm_sub_rev]

private theorem test_energy {n : ℕ} (x : Fin n → E) (η : List E) (f : E → E) :
    total (pattern x η) (f ∘ x) (f ∘ baseFree η) = placedLength (edges η) f := by
  refine (pattern_energy x (f ∘ x) η (f ∘ baseFree η)).trans ?_
  unfold placedLength
  congr 1
  apply List.map_congr_left
  intro e he
  have h (p : E) (hp : p ∈ η) :
      Sum.elim (f ∘ x) (f ∘ baseFree η) (encode x η p) = f p := by
    have hd := decode x η hp
    cases hslot : encode x η p with
    | inl i => simpa [hslot,Function.comp_def] using congrArg f hd
    | inr j => simpa [hslot,Function.comp_def] using congrArg f hd
  simp only [Function.comp_apply,h _ (edge_mem he).1,h _ (edge_mem he).2]

/-- The equalizers of all finite elastic-network envelopes that contain this placement
also contain a neighborhood of it. This definition only uses lengths and incidence lists. -/
def stablePlacements (n : ℕ) : Set (Fin n → E) :=
  {x | ∀ P : Pattern n, polygonLength x = envelope P x →
    ∀ᶠ y in 𝓝 x, polygonLength y = envelope P y}

theorem stablePlacements_dense (n : ℕ) : Dense (stablePlacements n) :=
  stable_anchors n polygonLength (polygonLength_continuous n)

/-- A dense set of original placements has the following property. A force-equivalent
competitor dominates the original length under every repositioning of joints that moves
the original marks sufficiently little. The neighborhood may depend on the competitor. -/
theorem stable_domination (n : ℕ) :
    stablePlacements n ⊆ {x : Fin n → E | ∀ η : List E, force (List.ofFn x) = force η →
      ∃ U ∈ 𝓝 x, ∀ f : E → E, f ∘ x ∈ U →
        ropeLength ((List.ofFn x).map f) ≤ ropeLength (η.map f)} := by
  intro x hx η he
  let P := pattern x η
  have eq₀ : polygonLength x = envelope P x := by
    apply le_antisymm
    · apply le_ciInf
      intro y
      rw [show total P x y = _ from pattern_energy x x η y]
      apply competitor_minimizes he
      intro z hz
      have hz' : z ∈ List.ofFn x := by
        simp only [endpoints,List.mem_toFinset,List.mem_append,List.mem_map] at hz
        rcases hz with ⟨p,h,rfl⟩ | ⟨p,h,rfl⟩
        · exact (edge_mem h).1
        · exact (edge_mem h).2
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz'
      exact encode_mark x η i _
    · have hb := envelope_le P x (baseFree η)
      have ht := test_energy x η id
      have hh := length_eq_of_force_eq he
      change envelope P x ≤ ropeLength (List.ofFn x)
      rw [hh]
      simpa [P,ropeLength,placedLength,edges] using hb.trans_eq ht
  have h := hx P eq₀
  refine ⟨{q | polygonLength q = envelope P q},h,?_⟩
  intro f hf
  change polygonLength (f ∘ x) = envelope P (f ∘ x) at hf
  rw [List.map_ofFn, ← polygonLength, hf,placed_length_map]
  exact (envelope_le P _ _).trans_eq (test_energy x η f)

theorem dense_local_domination (n : ℕ) :
    Dense {x : Fin n → E | ∀ η : List E, force (List.ofFn x) = force η →
      ∃ U ∈ 𝓝 x, ∀ f : E → E, f ∘ x ∈ U →
        ropeLength ((List.ofFn x).map f) ≤ ropeLength (η.map f)} :=
  (stablePlacements_dense n).mono (stable_domination n)

end
end RopeResearch
end

section
open OMA.S_mo_364543 Filter Topology Set
namespace RopeResearch
noncomputable section

/-- This linear map has squared length ‖v‖² - t (v·z)² for ‖z‖ ≤ 1 and |t| < 1. -/
def distort (t : ℝ) (z v : E) : E :=
  v + ((-t / (1 + Real.sqrt (1 - t * ‖z‖ ^ 2))) * inner ℝ v z) • z

private theorem disc_pos {t : ℝ} {z : E} (ht : t < 1) (hz : ‖z‖ ≤ 1) :
    0 < 1 - t * ‖z‖ ^ 2 := by
  by_cases h : 0 ≤ t
  · have hb : ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1-‖z‖), mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 1+‖z‖ by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hb h]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (sq_nonneg ‖z‖)]

theorem norm_distort_sq {t : ℝ} {z : E} (ht : t < 1) (hz : ‖z‖ ≤ 1) (v : E) :
    ‖distort t z v‖ ^ 2 = ‖v‖ ^ 2 - t * inner ℝ v z ^ 2 := by
  let s := Real.sqrt (1 - t * ‖z‖ ^ 2)
  have hs : s ^ 2 = 1 - t * ‖z‖ ^ 2 := Real.sq_sqrt (disc_pos ht hz).le
  have hd : 1+s ≠ 0 := by have : 0 ≤ s := Real.sqrt_nonneg _; linarith
  rw [distort,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  change ‖v‖ ^ 2 + 2 * (-t / (1+s) * inner ℝ v z * inner ℝ v z) + (-t / (1+s) * inner ℝ v z) ^ 2 * ‖z‖ ^ 2 = _
  field_simp [hd]
  linear_combination (t * inner ℝ v z ^ 2) * hs

theorem distort_sub (t : ℝ) (z a b : E) : distort t z (a-b) = distort t z a - distort t z b := by
  simp [distort,inner_sub_left,mul_sub,sub_smul]
  abel

theorem distort_near (t : ℝ) {z : E} (hz : ‖z‖ ≤ 1) (v : E) :
    dist (distort t z v) v ≤ |t| * ‖v‖ := by
  rw [dist_eq_norm,distort,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_mul,abs_div,abs_neg]
  have hp := Real.sqrt_nonneg (1 - t * ‖z‖ ^ 2)
  rw [abs_of_pos (by linarith : 0 < 1+Real.sqrt (1-t*‖z‖^2))]
  have hd : |t| / (1+Real.sqrt (1-t*‖z‖^2)) ≤ |t| := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [mul_nonneg (abs_nonneg t) hp]
  have hi := abs_real_inner_le_norm v z
  calc
    _ ≤ (|t| * ‖v‖) * 1 := by
      gcongr
      calc |inner ℝ v z| ≤ ‖v‖ * ‖z‖ := hi
           _ ≤ ‖v‖ := by simpa using (mul_le_mul_of_nonneg_left hz (norm_nonneg v))
    _ = _ := mul_one _

/-- A single neighborhood of zero in the distortion parameter works for all observation axes. -/
theorem uniform_marks {n : ℕ} (x : Fin n → E) {U : Set (Fin n → E)} (hU : U ∈ 𝓝 x) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ z : E, ‖z‖ ≤ 1 → distort t z ∘ x ∈ U := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
  have ht : ∀ᶠ t : ℝ in 𝓝 0, |t| * (‖x‖+1) < ε := by
    have h : Continuous (fun t : ℝ => |t| * (‖x‖+1)) := continuous_abs.mul continuous_const
    exact (h.continuousAt.eventually_lt continuousAt_const (by simpa using hε))
  filter_upwards [ht] with t ht z hz
  apply hball
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  have hi : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
  exact (distort_near t hz (x i)).trans_lt ((mul_le_mul_of_nonneg_left (by linarith : ‖x i‖ ≤ ‖x‖+1) (abs_nonneg t)).trans_lt ht)

end
end RopeResearch
end

section
open OMA.S_mo_364543 Filter Set Topology
namespace RopeResearch
noncomputable section

private def unitVector (v : E) : E := open Classical in
  if v = 0 then EuclideanSpace.single 0 (1 : ℝ) else ‖v‖⁻¹ • v

private theorem unit_norm (v : E) : ‖unitVector v‖ = 1 := by
  classical
  by_cases h : v = 0 <;> simp [unitVector,h,norm_smul]

private theorem unit_scaled (v : E) : ‖v‖ • unitVector v = v := by
  classical
  by_cases h : v = 0 <;> simp [unitVector,h,smul_smul]

private theorem distort_smul (t : ℝ) (z : E) (r : ℝ) (v : E) :
    distort t z (r • v) = r • distort t z v := by
  simp only [distort,smul_add,real_inner_smul_left,smul_smul]
  congr 2
  ring

private theorem normalized_response {t : ℝ} {z : E} (ht : t < 1) (hz : ‖z‖ ≤ 1) (v : E) :
    ‖distort t z v‖ = ‖v‖ * Real.sqrt (1 - t * inner ℝ z (unitVector v) ^ 2) := by
  have hh := norm_distort_sq ht hz (unitVector v)
  rw [unit_norm,one_pow,real_inner_comm z (unitVector v)] at hh
  rw [← hh,Real.sqrt_sq (norm_nonneg _), ← norm_smul_of_nonneg (norm_nonneg v),
    ← distort_smul,unit_scaled]

private def vec (γ : List E) (i : Fin (edges γ).length) : E :=
  ((edges γ).get i).2 - ((edges γ).get i).1

private theorem sum_map_eq {A : Type*} (l : List A) (f : A → ℝ) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  rw [← Fin.sum_ofFn]
  congr 1
  simpa [Function.comp_def] using (List.ofFn_getElem_eq_map l f).symm

private theorem total_mass (γ : List E) :
    (∑ i : Fin (edges γ).length, ‖vec γ i‖) = ropeLength γ := (sum_map_eq (edges γ) (fun e => ‖e.2-e.1‖)).symm

private theorem observed_score (γ : List E) {t : ℝ} {z : E} (ht : t < 1) (hz : ‖z‖ ≤ 1) :
    ropeLength (γ.map (distort t z)) =
      ∑ i : Fin (edges γ).length, ‖vec γ i‖ * Real.sqrt (1 - t * inner ℝ z (unitVector (vec γ i)) ^ 2) := by
  rw [placed_length_map,placedLength,sum_map_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [← distort_sub]
  exact normalized_response ht hz _

/-- For a stable placement, the length comparison becomes an equality after axial distortions,
uniformly for all sufficiently small t and axes z in the open unit ball. -/
theorem observed_lengths_of_domination {n : ℕ} (x : Fin n → E) (η : List E)
    (he : force (List.ofFn x) = force η)
    (h : ∃ U ∈ 𝓝 x, ∀ f : E → E, f ∘ x ∈ U → ropeLength ((List.ofFn x).map f) ≤ ropeLength (η.map f)) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ z : E, ‖z‖ < 1 →
      ropeLength ((List.ofFn x).map (distort t z)) = ropeLength (η.map (distort t z)) := by
  obtain ⟨U,hU,hdom⟩ := h
  filter_upwards [uniform_marks x hU,gt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t marks ht
  let γ := List.ofFn x
  let f : ℝ → ℝ := fun s => Real.sqrt (1 - t*s^2)
  have mass : (∑ i, ‖vec γ i‖) = ∑ j, ‖vec η j‖ := by
    rw [total_mass,total_mass]; exact length_eq_of_force_eq he
  have avg := axis_average_rigidity (fun i => unitVector (vec γ i)) (fun i => unitVector (vec η i))
    (fun i => ‖vec γ i‖) (fun i => ‖vec η i‖) (fun i => unit_norm _) (fun i => unit_norm _) f
    (by fun_prop) mass
  have hle (z : E) (hz : ‖z‖ < 1) := hdom (distort t z) (marks z hz.le)
  intro z hz
  rw [observed_score _ ht hz.le, observed_score _ ht hz.le]
  apply avg _ z hz
  intro w hw
  exact (observed_score γ ht hw.le).symm.le.trans ((hle w hw).trans (observed_score η ht hw.le).le)

end
end RopeResearch
end

section
open OMA.S_mo_364543 Set Filter Topology
namespace RopeResearch
noncomputable section

theorem nonzero_of_isRope : ∀ {γ : List E}, IsRope γ → nonzeroEdges γ
  | [], _ => by simp [nonzeroEdges]
  | [_], _ => by simp [nonzeroEdges]
  | a::b::l, h => by
    have hb : IsRope (b::l) := by
      intro i hi
      exact h (i+1) (by simpa using hi)
    have ha := h 0 (by simp)
    intro e he
    simp only [List.tail_cons,List.zip_cons_cons,List.mem_cons] at he
    rcases he with rfl | he
    · exact Ne.symm ha
    · exact nonzero_of_isRope hb e he

private theorem nonzero_map (l : List E) (H : nonzeroEdges l) {f : E → E} (hf : Function.Injective f) :
    nonzeroEdges (l.map f) := by
  intro e he
  rw [← List.map_tail,List.zip_map] at he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  exact fun h => H p hp (hf h)

theorem distort_injective {t : ℝ} (ht : |t| < 1) {z : E} (hz : ‖z‖ ≤ 1) :
    Function.Injective (distort t z) := by
  intro a b h
  have he : distort t z (a-b) = 0 := by rw [distort_sub,h,sub_self]
  have hn := distort_near t hz (a-b)
  rw [he,dist_zero_left] at hn
  by_contra hab
  have hp : 0 < ‖a-b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  nlinarith [mul_lt_mul_of_pos_right ht hp]

private def perturb (y : E → E) (u : ℝ) (v : E) := v+u • y v

private theorem perturb_length (l : List E) (y : E → E) (u : ℝ) :
    ropeLength (l.map (perturb y u)) = perturbedLength (edges l) y u := by
  rw [placed_length_map]
  unfold placedLength perturbedLength
  congr 1
  apply List.map_congr_left
  intro e _
  unfold perturb
  rw [smul_sub]
  congr 1
  abel

/-- This is a statement about the actual force of original source lists, with no assumptions
on the combinatorial structure of the competing rope beyond nonzero consecutive edges. -/
theorem stable_transport (n : ℕ) :
    stablePlacements n ⊆ {x : Fin n → E | IsRope (List.ofFn x) → ∀ η : List E, IsRope η →
      force (List.ofFn x) = force η → ∀ᶠ t : ℝ in 𝓝 0, ∀ z : E, ‖z‖ < 1 →
      force ((List.ofFn x).map (distort t z)) = force (η.map (distort t z))} := by
  intro x hstable hγ η hη he
  have hx := stable_domination n hstable
  obtain H := hx η he
  have lens := observed_lengths_of_domination x η he H
  obtain ⟨U,hU,dom⟩ := H
  have ht : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 :=
    continuous_abs.continuousAt.eventually_lt continuousAt_const (by norm_num)
  filter_upwards [lens,uniform_marks x (interior_mem_nhds.mpr hU),ht] with t eqs hm ht z hz
  let T := distort t z
  have hi := distort_injective ht hz.le
  apply force_eq_of_touching (nonzero_map _ (nonzero_of_isRope hγ) hi)
    (nonzero_map _ (nonzero_of_isRope hη) hi) (eqs z hz)
  intro y
  have hc : Continuous (fun s : ℝ => (perturb y s ∘ T) ∘ x) := by
    apply continuous_pi
    intro i
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), (perturb y s ∘ T) ∘ x ∈ U := by
    apply hc.continuousAt
    have hmem := hm z hz.le
    simpa [T,perturb,Function.comp_def] using (mem_interior_iff_mem_nhds.mp hmem)
  filter_upwards [hnear] with s hs
  have hn := dom (perturb y s ∘ T) hs
  rw [← List.map_map,← List.map_map,perturb_length,perturb_length] at hn
  exact hn

theorem dense_force_transport (n : ℕ) :
    Dense {x : Fin n → E | IsRope (List.ofFn x) → ∀ η : List E, IsRope η →
      force (List.ofFn x) = force η → ∀ᶠ t : ℝ in 𝓝 0, ∀ z : E, ‖z‖ < 1 →
      force ((List.ofFn x).map (distort t z)) = force (η.map (distort t z))} :=
  (stablePlacements_dense n).mono (stable_transport n)

end
end RopeResearch
end

section
open OMA.S_mo_364543 Filter Topology Set
namespace RopeResearch
noncomputable section

private theorem half_axis {u : E} (hu : ‖u‖ = 1) {t : ℝ} (ht : t < 1) :
    distort (4*t) ((1/2 : ℝ) • u) = stretch u (Real.sqrt (1-t)) := by
  funext v
  simp only [distort,stretch,real_inner_smul_right,norm_smul,hu,mul_one,Real.norm_eq_abs,smul_smul]
  congr 2
  norm_num
  rw [show 1-4*t*(1/4:ℝ) = 1-t by ring]
  have h := Real.sq_sqrt (show 0 ≤ 1-t by linarith)
  have hd : 1+Real.sqrt (1-t) ≠ 0 := by positivity
  field_simp [hd]
  linear_combination (-4 * inner ℝ v u) * h

private theorem stretch_sub (u : E) (r : ℝ) (a b : E) :
    stretch u r (a-b) = stretch u r a - stretch u r b := by
  simp [stretch,inner_sub_left,mul_sub,sub_smul]; abel

private theorem stretch_smul (u : E) (r s : ℝ) (v : E) :
    stretch u r (s • v) = s • stretch u r v := by
  simp only [stretch,real_inner_smul_left,smul_add,smul_smul]
  congr 2
  ring

private theorem unit_scale (e : E × E) (h : e.2 ≠ e.1) : ‖direction e.1 e.2‖ = 1 := by
  simp [direction,norm_smul,sub_ne_zero.mpr h]

private theorem edge_transformed (e : E × E) (u : E) (r : ℝ) (h : e.2 ≠ e.1) :
    direction (stretch u r e.1) (stretch u r e.2) =
      direction 0 (stretch u r (direction e.1 e.2)) := by
  have he : ‖e.2-e.1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  simp only [direction,sub_zero,← stretch_sub,stretch_smul,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,smul_smul]
  rw [mul_inv_rev]
  congr 1
  field_simp

def incidence (p : E) (e : E × E) : ℝ := open Classical in
  (if p = e.2 then 1 else 0) - (if p = e.1 then 1 else 0)

abbrev EdgeIndex (γ : List E) := Fin (edges γ).length
def edgeAt (γ : List E) (i : EdgeIndex γ) : E × E := (edges γ).get i
def tangent (γ : List E) (i : EdgeIndex γ) := direction (edgeAt γ i).1 (edgeAt γ i).2

def lineCharge (γ : List E) (p u : E) : ℝ :=
  ∑ i : EdgeIndex γ, if inner ℝ (tangent γ i) u ^ 2 = 1 then
    incidence p (edgeAt γ i) * inner ℝ (tangent γ i) u else 0

private theorem tangent_unit (γ : List E) (h : nonzeroEdges γ) (i : EdgeIndex γ) :
    ‖tangent γ i‖ = 1 :=
  unit_scale _ (h _ (List.get_mem _ _))

private theorem stretch_force (γ : List E) (p u : E) (r : ℝ)
    (h : nonzeroEdges γ) (hinj : Function.Injective (stretch u r)) :
    force (γ.map (stretch u r)) (stretch u r p) =
    ∑ i : EdgeIndex γ, incidence p (edgeAt γ i) • direction 0 (stretch u r (tangent γ i)) := by
  classical
  unfold force
  rw [← List.map_tail,List.zip_map,List.map_map, ← Fin.sum_ofFn]
  congr 1
  rw [show (List.ofFn fun i => incidence p (edgeAt γ i) • direction 0 (stretch u r (tangent γ i))) = (edges γ).map (fun e => incidence p e • direction 0 (stretch u r (direction e.1 e.2))) from List.ofFn_getElem_eq_map (edges γ) (fun e => incidence p e • direction 0 (stretch u r (direction e.1 e.2)))]
  apply List.map_congr_left
  intro e he
  simp only [Function.comp_apply,Prod.map_fst,Prod.map_snd,hinj.eq_iff]
  rw [edge_transformed e u r (h e he)]
  rfl

/-- For every competitor of a dense class of actual ropes the endpoint charges are identical,
separately at every point and on every oriented line through it. -/
theorem stable_line_charge (n : ℕ) :
    stablePlacements n ⊆ {x : Fin n → E | IsRope (List.ofFn x) → ∀ η : List E, IsRope η →
      force (List.ofFn x) = force η → ∀ p u, ‖u‖ = 1 → lineCharge (List.ofFn x) p u = lineCharge η p u} := by
  intro x hstable hg η he hF p u hu
  have hx := stable_transport n hstable
  let γ := List.ofFn x
  have h4 : Tendsto (fun t : ℝ => 4*t) (𝓝 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => 4*t) (𝓝 0) (𝓝 (4*(0:ℝ))) := tendsto_const_nhds.mul tendsto_id
    simpa only [mul_zero] using h
  have hz : ‖(1/2 : ℝ) • u‖ < 1 := by rw [norm_smul,hu]; norm_num
  have trans := h4.eventually (hx hg η he hF)
  let G := EdgeIndex γ
  let H := EdgeIndex η
  let v : G ⊕ H → E := Sum.elim (tangent γ) (tangent η)
  let a : G ⊕ H → ℝ := Sum.elim (fun i => incidence p (edgeAt γ i)) (fun i => -incidence p (edgeAt η i))
  have units (i : G ⊕ H) : ‖v i‖ = 1 := by
    cases i with
    | inl i => exact tangent_unit γ (nonzero_of_isRope hg) i
    | inr i => exact tangent_unit η (nonzero_of_isRope he) i
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, |4*t| < 1 := h4.eventually (continuous_abs.continuousAt.eventually_lt continuousAt_const (by norm_num))
  have iden : ∀ᶠ t : ℝ in 𝓝 0, ∑ i, a i • direction 0 (stretch u (Real.sqrt (1-t)) (v i)) = 0 := by
    filter_upwards [trans,hsmall,gt_mem_nhds (show (0:ℝ)<1 by norm_num)] with t ht hb ht1
    have hf := ht ((1/2:ℝ) • u) hz
    have hm := half_axis hu ht1
    rw [hm] at hf
    have hi : Function.Injective (stretch u (Real.sqrt (1-t))) := by
      rw [← hm]
      exact distort_injective hb hz.le
    have h := congrFun hf (stretch u (Real.sqrt (1-t)) p)
    rw [stretch_force _ p u _ (nonzero_of_isRope hg) hi, stretch_force _ p u _ (nonzero_of_isRope he) hi] at h
    simp only [Fintype.sum_sum_type,a,v,Sum.elim_inl,Sum.elim_inr,neg_smul,Finset.sum_neg_distrib]
    exact sub_eq_zero.mpr h
  have hsum := recover_parallel_force a v u hu units iden
  have hn (P : Prop) [Decidable P] (v : ℝ) : (if P then -v else 0) = -(if P then v else 0) := by split_ifs <;> simp
  simp only [Fintype.sum_sum_type,a,v,Sum.elim_inl,Sum.elim_inr,neg_mul,hn,Finset.sum_neg_distrib] at hsum
  exact sub_eq_zero.mp hsum

theorem dense_line_charge (n : ℕ) :
    Dense {x : Fin n → E | IsRope (List.ofFn x) → ∀ η : List E, IsRope η →
      force (List.ofFn x) = force η → ∀ p u, ‖u‖ = 1 → lineCharge (List.ofFn x) p u = lineCharge η p u} :=
  (stablePlacements_dense n).mono (stable_line_charge n)

end
end RopeResearch
end

section
open OMA.S_mo_364543
namespace RopeResearch
noncomputable section

def pointOn (a u : E) (k : ℝ) := a + k • u
def coordinate (a u p : E) := inner ℝ (p-a) u
def onAxis (a u p : E) : Prop := pointOn a u (coordinate a u p) = p

theorem coordinate_point (a u : E) (hu : ‖u‖ = 1) (k : ℝ) : coordinate a u (pointOn a u k) = k := by
  simp [coordinate,pointOn,real_inner_smul_left,real_inner_self_eq_norm_sq,hu]

private theorem add_axis (a u p : E) (hu : ‖u‖ = 1) (k : ℝ) (hp : onAxis a u p) :
    onAxis a u (p+k • u) := by
  have hcoord : coordinate a u (p+k • u) = coordinate a u p+k := by
    simp only [coordinate,show p+k • u-a = (p-a)+k • u by abel,
      inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
  unfold onAxis
  rw [hcoord]
  change a+(coordinate a u p+k) • u = _
  rw [add_smul,← add_assoc]
  exact congrArg (·+k • u) hp

open Classical in
def bounds (a u : E) (e : E × E) : ℝ × ℝ :=
  if onAxis a u e.1 ∧ onAxis a u e.2 then
    (min (coordinate a u e.1) (coordinate a u e.2), max (coordinate a u e.1) (coordinate a u e.2))
  else (0,0)

private theorem proj_endpoint (a u p : E) (hu : ‖u‖ = 1) (hp : onAxis a u p) (k : ℝ) :
    pointOn a u k = p ↔ coordinate a u p = k := by
  constructor
  · intro he; rw [← he,coordinate_point a u hu]
  · rintro rfl; exact hp

private theorem axis_delta (a u : E) {p q : E} (hp : onAxis a u p) (hq : onAxis a u q) :
    q-p = (coordinate a u q-coordinate a u p) • u := by
  rw [sub_smul]
  have hp' : a+coordinate a u p • u = p := hp
  have hq' : a+coordinate a u q • u = q := hq
  calc q-p = (a+coordinate a u q • u)-(a+coordinate a u p • u) := by rw [hp',hq']
       _ = _ := by abel

private theorem term_charge (a u : E) (hu : ‖u‖ = 1) (k : ℝ) (e : E × E) (hne : e.2 ≠ e.1) :
    (((if (bounds a u e).2 = k then (1:ℝ) else 0) - (if (bounds a u e).1 = k then 1 else 0))) =
    (if inner ℝ (direction e.1 e.2) u ^ 2 = 1 then
      incidence (pointOn a u k) e * inner ℝ (direction e.1 e.2) u else 0) := by
  classical
  let d := direction e.1 e.2
  have hd : ‖d‖ = 1 := by simp [d,direction,norm_smul,sub_ne_zero.mpr hne]
  have hvec : ‖e.2-e.1‖ • d = e.2-e.1 := by simp [d,direction,smul_smul,sub_ne_zero.mpr hne]
  by_cases hb : onAxis a u e.1 ∧ onAxis a u e.2
  · have hdiff := axis_delta a u hb.1 hb.2
    have hn : coordinate a u e.2 ≠ coordinate a u e.1 := by
      intro h
      exact hne (sub_eq_zero.mp (by simpa [h] using hdiff))
    have hi (p : E) (hp : onAxis a u p) := proj_endpoint a u p hu hp k
    let b := coordinate a u e.2 - coordinate a u e.1
    have ht : direction e.1 e.2 = (|b|⁻¹ * b) • u := by
      rw [direction,hdiff,norm_smul,hu,mul_one,Real.norm_eq_abs,smul_smul]
    rcases lt_or_gt_of_ne hn with h | h
    · have hneg : b < 0 := sub_neg.mpr h
      have hc : |b|⁻¹ * b = -1 := by rw [abs_of_neg hneg]; field_simp [hneg.ne]
      simp [bounds,hb,incidence,hi _ hb.1,hi _ hb.2,min_eq_right h.le,max_eq_left h.le,
        ht,hc,hu]
    · have hpos : 0 < b := sub_pos.mpr h
      have hc : |b|⁻¹ * b = 1 := by rw [abs_of_pos hpos]; exact inv_mul_cancel₀ hpos.ne'
      simp [bounds,hb,incidence,hi _ hb.1,hi _ hb.2,min_eq_left h.le,max_eq_right h.le,
        ht,hc,hu]
  · simp only [bounds,if_neg hb,sub_self]
    split_ifs with h
    · have hdir : d = u ∨ d = -u := by
        rcases sq_eq_one_iff.mp h with h|h
        · exact Or.inl ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hd hu).mp h)
        · exact Or.inr ((inner_eq_neg_one_iff_of_norm_eq_one (𝕜 := ℝ) hd hu).mp h)
      obtain ⟨c,hc⟩ : ∃ c : ℝ, e.2-e.1 = c • u := by
        rcases hdir with h'|h'
        · exact ⟨_, hvec.symm.trans (by rw [h'])⟩
        · exact ⟨-‖e.2-e.1‖, hvec.symm.trans (by rw [h']; simp)⟩
      have hbase : onAxis a u (pointOn a u k) := by simp [onAxis,coordinate_point a u hu]
      have h₁ : pointOn a u k ≠ e.1 := by
        intro eq
        have hq := add_axis a u e.1 hu c (eq ▸ hbase)
        exact hb ⟨eq ▸ hbase,(show e.1+c • u = e.2 by rw [← hc]; abel) ▸ hq⟩
      have h₂ : pointOn a u k ≠ e.2 := by
        intro eq
        have hp := add_axis a u e.2 hu (-c) (eq ▸ hbase)
        exact hb ⟨(show e.2+(-c) • u = e.1 by rw [neg_smul,← hc]; abel) ▸ hp,eq ▸ hbase⟩
      simp [incidence,h₁,h₂]
    · rfl

def leftEnd (γ : List E) (a u : E) (i : EdgeIndex γ) := (bounds a u (edgeAt γ i)).1
def rightEnd (γ : List E) (a u : E) (i : EdgeIndex γ) := (bounds a u (edgeAt γ i)).2
def strands (γ : List E) (a u : E) := crossingCount (leftEnd γ a u) (rightEnd γ a u)

private theorem bounds_ordered (γ : List E) (a u : E) (i : EdgeIndex γ) : leftEnd γ a u i ≤ rightEnd γ a u i := by
  unfold leftEnd rightEnd bounds
  split_ifs <;> simp

private theorem endpoint_charge (γ : List E) (hγ : IsRope γ) (a u : E) (hu : ‖u‖ = 1) (k : ℝ) :
    (charge (leftEnd γ a u) (rightEnd γ a u) k : ℝ) = lineCharge γ (pointOn a u k) u := by
  classical
  unfold charge lineCharge
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  have hh := term_charge a u hu k (edgeAt γ i) (nonzero_of_isRope hγ _ (List.get_mem _ _))
  simp only [leftEnd,rightEnd,tangent,Int.cast_ite,Int.cast_one,Int.cast_zero]
  convert! hh using 1

theorem stable_equal_strands (n : ℕ) :
    stablePlacements n ⊆ {x : Fin n → E | IsRope (List.ofFn x) → ∀ η : List E, IsRope η →
      force (List.ofFn x) = force η → ∀ a u, ‖u‖ = 1 → strands (List.ofFn x) a u = strands η a u} := by
  intro x hstable hg η he H a u hu
  have hx := stable_line_charge n hstable
  apply count_eq_of_charge_eq _ _ _ _ (bounds_ordered _ _ _) (bounds_ordered _ _ _)
  funext k
  have hr := (endpoint_charge _ hg a u hu k).trans ((hx hg η he H (pointOn a u k) u hu).trans (endpoint_charge _ he a u hu k).symm)
  exact_mod_cast hr

theorem dense_equal_strands (n : ℕ) :
    Dense {x : Fin n → E | IsRope (List.ofFn x) → ∀ η : List E, IsRope η →
      force (List.ofFn x) = force η → ∀ a u, ‖u‖ = 1 → strands (List.ofFn x) a u = strands η a u} :=
  (stablePlacements_dense n).mono (stable_equal_strands n)

end
end RopeResearch
end

section
open OMA.S_mo_364543 Set
namespace RopeResearch
noncomputable section
open Classical in
def rayHits (e : E × E) (p u : E) : Prop :=
  (bounds p u e).1 ≤ 0 ∧ 0 < (bounds p u e).2

instance (e : E × E) (p u : E) : Decidable (rayHits e p u) :=
  inferInstanceAs (Decidable ((bounds p u e).1 ≤ 0 ∧ 0 < (bounds p u e).2))

def edgeDegree (e : E × E) (p : E) : ℤ := open Classical in
  if p ∈ segment ℝ e.1 e.2 then (if p = e.2 then 0 else 1) + (if p = e.1 then 0 else 1) else 0

private theorem axisAt (p u : E) (hu : ‖u‖ = 1) (s : ℝ) :
    onAxis p u (p+s • u) := by
  change pointOn p u (coordinate p u (pointOn p u s)) = pointOn p u s
  rw [coordinate_point p u hu]

private theorem endpointParam {e : E × E} (hne : e.2 ≠ e.1) :
    e.2-e.1 = ‖e.2-e.1‖ • direction e.1 e.2 := by
  simp [direction,smul_smul,sub_ne_zero.mpr hne]

private theorem ray_swap (a b p u : E) : rayHits (b,a) p u ↔ rayHits (a,b) p u := by
  classical
  simp [rayHits,bounds,and_comm,min_comm,max_comm]

private theorem ray_forward {e : E × E} {p : E} (hne : e.2 ≠ e.1)
    (hp : p ∈ segment ℝ e.1 e.2) (hr : p ≠ e.2) : rayHits e p (direction e.1 e.2) := by
  classical
  rw [segment_eq_image'] at hp
  obtain ⟨s,⟨hs,hs'⟩,hp⟩ := hp
  let d := direction e.1 e.2
  let l := ‖e.2-e.1‖
  have hd : ‖d‖ = 1 := by simp [d,direction,norm_smul,sub_ne_zero.mpr hne]
  have hl : 0 < l := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hvec : e.2-e.1 = l • d := endpointParam hne
  have hlt : s < 1 := lt_of_le_of_ne hs' (fun h => hr (by simpa [h] using hp.symm))
  change e.1+s • (e.2-e.1) = p at hp
  rw [hvec,smul_smul] at hp
  have ha : p+(-(s*l)) • d = e.1 := by rw [← hp,neg_smul]; abel
  have hb : p+((1-s)*l) • d = e.2 := by
    rw [← hp,sub_mul,one_mul,sub_smul,← hvec]; abel
  have ca : coordinate p d e.1 = -(s*l) := ha ▸ coordinate_point p d hd _
  have cb : coordinate p d e.2 = (1-s)*l := hb ▸ coordinate_point p d hd _
  have oa : onAxis p d e.1 := ha ▸ axisAt p d hd _
  have ob : onAxis p d e.2 := hb ▸ axisAt p d hd _
  change (bounds p d e).1 ≤ 0 ∧ 0 < (bounds p d e).2
  simp only [bounds,if_pos (And.intro oa ob),ca,cb,min_le_iff,lt_max_iff]
  exact ⟨Or.inl (by nlinarith),Or.inr (mul_pos (sub_pos.mpr hlt) hl)⟩

private theorem ray_classify {e : E × E} {p u : E} (hu : ‖u‖ = 1)
    (h : rayHits e p u) : p ∈ segment ℝ e.1 e.2 ∧
      ((p ≠ e.2 ∧ u = direction e.1 e.2) ∨ (p ≠ e.1 ∧ u = direction e.2 e.1)) := by
  classical
  by_cases ho : onAxis p u e.1 ∧ onAxis p u e.2
  · let a := coordinate p u e.1
    let b := coordinate p u e.2
    have ha : p+a • u = e.1 := ho.1
    have hb : p+b • u = e.2 := ho.2
    have hh : min a b ≤ 0 ∧ 0 < max a b := by simpa [rayHits,bounds,ho,a,b] using h
    have dir {c d : ℝ} (hcd : c < d) :
        direction (p+c • u) (p+d • u) = u := by
      have sub : (p+d • u)-(p+c • u) = (d-c) • u := by rw [sub_smul]; abel
      simp [direction,sub,norm_smul,hu,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hcd),smul_smul,(sub_pos.mpr hcd).ne']
    have mem {c d : ℝ} (hc : c ≤ 0) (hd : 0 < d) :
        p ∈ segment ℝ (p+c • u) (p+d • u) := by
      rw [segment_eq_image']
      have delt : 0 < d-c := by linarith
      refine ⟨-c/(d-c),⟨div_nonneg (by linarith) delt.le,(div_le_one delt).mpr (by linarith)⟩,?_⟩
      have sub : (p+d • u)-(p+c • u) = (d-c) • u := by rw [sub_smul]; abel
      dsimp only
      rw [sub,smul_smul,div_mul_cancel₀ _ delt.ne',neg_smul]; abel
    have nep {c : ℝ} (hc : 0 < c) : p ≠ p+c • u := by
      intro he
      have := congrArg (coordinate p u) he
      change coordinate p u p = coordinate p u (pointOn p u c) at this
      rw [coordinate_point p u hu] at this
      simp [coordinate] at this
      linarith
    rw [← ha,← hb]
    rcases le_total a b with hab|hab
    · rw [min_eq_left hab,max_eq_right hab] at hh
      exact ⟨mem hh.1 hh.2,Or.inl ⟨nep hh.2,(dir (lt_of_le_of_lt hh.1 hh.2)).symm⟩⟩
    · rw [min_eq_right hab,max_eq_left hab] at hh
      rw [segment_symm]
      exact ⟨mem hh.1 hh.2,Or.inr ⟨nep hh.2,(dir (lt_of_le_of_lt hh.1 hh.2)).symm⟩⟩
  · simp [rayHits,bounds,ho] at h

theorem ray_hits_iff {e : E × E} {p u : E} (hne : e.2 ≠ e.1) (hu : ‖u‖ = 1) :
    rayHits e p u ↔ p ∈ segment ℝ e.1 e.2 ∧
      ((p ≠ e.2 ∧ u = direction e.1 e.2) ∨ (p ≠ e.1 ∧ u = direction e.2 e.1)) := by
  refine ⟨ray_classify hu,?_⟩
  rintro ⟨hp,⟨hr,rfl⟩|⟨hl,rfl⟩⟩
  · exact ray_forward hne hp hr
  · apply (ray_swap e.1 e.2 p _).mp
    exact ray_forward (e := (e.2,e.1)) hne.symm (segment_symm ℝ e.1 e.2 ▸ hp) hl

def degreeAt (γ : List E) (p : E) : ℤ := ∑ i : EdgeIndex γ, edgeDegree (edgeAt γ i) p

open Classical in
def directions (γ : List E) : Finset E :=
  Finset.univ.image (tangent γ) ∪ Finset.univ.image (fun i : EdgeIndex γ =>
    direction (edgeAt γ i).2 (edgeAt γ i).1)

private theorem degree_sum {e : E × E} (p : E) (hne : e.2 ≠ e.1) (s : Finset E)
    (hu : ∀ u ∈ s, ‖u‖ = 1) (hf : direction e.1 e.2 ∈ s) (hb : direction e.2 e.1 ∈ s) :
    (∑ u ∈ s, if rayHits e p u then (1:ℤ) else 0) = edgeDegree e p := by
  classical
  have diff : direction e.1 e.2 ≠ direction e.2 e.1 := by
    have hv : direction e.2 e.1 = -direction e.1 e.2 := by
      unfold direction; rw [← neg_sub e.2 e.1,norm_neg,smul_neg]
    have hn : ‖direction e.1 e.2‖ = 1 := by simp [direction,norm_smul,sub_ne_zero.mpr hne]
    intro eq
    rw [hv] at eq
    have h2 : (2:ℝ) • direction e.1 e.2 = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp eq
    have hz : direction e.1 e.2 = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
    simp [hz] at hn
  by_cases hp : p ∈ segment ℝ e.1 e.2
  · have each (u) (h : u ∈ s) :
        (if rayHits e p u then (1:ℤ) else 0) =
        (if u = direction e.1 e.2 then (if p = e.2 then 0 else 1) else 0) +
        (if u = direction e.2 e.1 then (if p = e.1 then 0 else 1) else 0) := by
      rw [if_congr (ray_hits_iff hne (hu u h)) rfl rfl]
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl each,Finset.sum_add_distrib]
    simp [edgeDegree,hp,hb,hf]
  · have hz (u) (h : u ∈ s) : ¬ rayHits e p u := fun hr => hp ((ray_classify (hu u h) hr).1)
    simpa [edgeDegree,hp] using Finset.sum_eq_zero (fun u h => if_neg (hz u h) :
      ∀ u ∈ s, (if rayHits e p u then (1:ℤ) else 0) = 0)

private theorem unit_mem_dirs (γ : List E) (h : IsRope γ) (u : E) (hu : u ∈ directions γ) : ‖u‖ = 1 := by
  classical
  simp only [directions,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at hu
  rcases hu with ⟨i,rfl⟩|⟨i,rfl⟩
  · have hn : (edgeAt γ i).2 ≠ (edgeAt γ i).1 := nonzero_of_isRope h _ (List.get_mem _ _)
    simp [tangent,direction,norm_smul,sub_ne_zero.mpr hn]
  · have hn : (edgeAt γ i).2 ≠ (edgeAt γ i).1 := nonzero_of_isRope h _ (List.get_mem _ _)
    simp [direction,norm_smul,sub_ne_zero.mpr hn.symm]

private theorem total_rays (γ : List E) (hg : IsRope γ) (p : E) (s : Finset E)
    (hs : directions γ ⊆ s) (hu : ∀ u ∈ s, ‖u‖ = 1) :
    (∑ u ∈ s, strands γ p u 0) = degreeAt γ p := by
  classical
  change (∑ u ∈ s, ∑ i : EdgeIndex γ, if rayHits (edgeAt γ i) p u then (1:ℤ) else 0) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply degree_sum p (nonzero_of_isRope hg _ (List.get_mem _ _)) s hu
  · exact hs (Finset.mem_union_left _ (Finset.mem_image_of_mem (tangent γ) (Finset.mem_univ i)))
  · exact hs (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

theorem degree_eq_of_strands {γ η : List E} (hg : IsRope γ) (he : IsRope η)
    (h : ∀ p u, ‖u‖ = 1 → strands γ p u = strands η p u) :
    degreeAt γ = degreeAt η := by
  classical
  let s := directions γ ∪ directions η
  have hu (u : E) (hu : u ∈ s) : ‖u‖ = 1 := by
    rcases Finset.mem_union.mp hu with h|h
    · exact unit_mem_dirs γ hg u h
    · exact unit_mem_dirs η he u h
  funext p
  rw [← total_rays γ hg p s Finset.subset_union_left hu,← total_rays η he p s Finset.subset_union_right hu]
  exact Finset.sum_congr rfl (fun u hm => congrFun (h p u (hu u hm)) 0)

theorem stable_equal_degrees (n : ℕ) :
    stablePlacements n ⊆ {x : Fin n → E | IsRope (List.ofFn x) → ∀ η : List E, IsRope η →
      force (List.ofFn x) = force η → degreeAt (List.ofFn x) = degreeAt η} := by
  intro x hstable hg η he H
  have hx := stable_equal_strands n hstable
  exact degree_eq_of_strands hg he (hx hg η he H)

theorem dense_equal_degrees (n : ℕ) :
    Dense {x : Fin n → E | IsRope (List.ofFn x) → ∀ η : List E, IsRope η →
      force (List.ofFn x) = force η → degreeAt (List.ofFn x) = degreeAt η} :=
  (stablePlacements_dense n).mono (stable_equal_degrees n)


end
end RopeResearch
end

section
open OMA.S_mo_364543 Set
namespace RopeResearch
noncomputable section

private theorem degree_list (l : List E) (p : E) :
    degreeAt l p = ((edges l).map (fun e => edgeDegree e p)).sum := by
  rw [degreeAt,← Fin.sum_ofFn]
  rw [show (List.ofFn fun i : EdgeIndex l => edgeDegree (edgeAt l i) p) =
    (edges l).map (fun e => edgeDegree e p) from List.ofFn_getElem_eq_map (edges l) (fun e => edgeDegree e p)]

@[simp] theorem degree_nil (p : E) : degreeAt [] p = 0 := by simp [degree_list,edges]
@[simp] theorem degree_single (a p : E) : degreeAt [a] p = 0 := by simp [degree_list,edges]
theorem degree_cons (a b : E) (l : List E) (p : E) :
    degreeAt (a::b::l) p = edgeDegree (a,b) p + degreeAt (b::l) p := by
  simp [degree_list,edges]

private theorem edge_nonneg (e : E × E) (p : E) : 0 ≤ edgeDegree e p := by
  classical
  unfold edgeDegree; split_ifs <;> decide
private theorem edge_pos {a b p : E} (hn : a ≠ b) (hp : p ∈ segment ℝ a b) :
    0 < edgeDegree (a,b) p := by
  classical
  simp only [edgeDegree,hp,if_true]; split_ifs <;> simp_all
private theorem edge_inner {a b p : E} (ha : p ≠ a) (hb : p ≠ b) (hp : p ∈ segment ℝ a b) :
    edgeDegree (a,b) p = 2 := by simp [edgeDegree,ha,hb,hp]
private theorem edge_at_start {a b : E} (h : a ≠ b) : edgeDegree (a,b) a = 1 := by
  simp [edgeDegree,h,left_mem_segment]
private theorem edge_at_end {a b : E} (h : a ≠ b) : edgeDegree (a,b) b = 1 := by
  simp [edgeDegree,h.symm,right_mem_segment]

theorem degree_nonneg (l : List E) (p : E) : 0 ≤ degreeAt l p := Finset.sum_nonneg (fun _ _ => edge_nonneg _ _)
private theorem rope_tail {a : E} {l : List E} (h : IsRope (a::l)) : IsRope l :=
  fun i hi => h (i+1) (by simpa using hi)
private theorem rope_cons_ne {a b : E} {l : List E} (h : IsRope (a::b::l)) : a ≠ b := h 0 (by simp)

def occupied (l : List E) (p : E) : Prop := ∃ e ∈ edges l, p ∈ segment ℝ e.1 e.2

theorem degree_positive_iff {l : List E} (h : IsRope l) (p : E) :
    0 < degreeAt l p ↔ occupied l p := by
  classical
  rw [degreeAt,Finset.sum_pos_iff_of_nonneg (fun _ _ => edge_nonneg _ _)]
  constructor
  · rintro ⟨i,_,hi⟩
    refine ⟨edgeAt l i,List.get_mem _ _,?_⟩
    by_contra hh
    simp [edgeDegree,hh] at hi
  · rintro ⟨e,he,hp⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp he
    refine ⟨i,Finset.mem_univ _,?_⟩
    change 0 < edgeDegree ((edges l).get i) p
    rw [hi]; exact edge_pos (nonzero_of_isRope h e he).symm hp

private def δ (a p : E) : ℤ := open Classical in if p=a then 1 else 0

private theorem edge_parity {a b : E} (hne : a ≠ b) (p : E) :
    ∃ k : ℤ, edgeDegree (a,b) p = δ a p + δ b p + 2*k := by
  classical
  by_cases ha : p = a
  · subst p; exact ⟨0,by simp [edge_at_start hne,δ,hne]⟩
  by_cases hb : p = b
  · subst p; exact ⟨0,by simp [edge_at_end hne,δ,hne.symm]⟩
  by_cases hp : p ∈ segment ℝ a b
  · exact ⟨1,by simp [edgeDegree,hp,ha,hb,δ]⟩
  · exact ⟨0,by simp [edgeDegree,hp,ha,hb,δ]⟩

private theorem path_parity (l : List E) (a : E) (h : IsRope (a::l)) (p : E) :
    ∃ k : ℤ, degreeAt (a::l) p = δ a p + δ ((a::l).getLast (by simp)) p + 2*k := by
  induction l generalizing a with
  | nil => exact ⟨-δ a p,by simp; ring⟩
  | cons b l ih =>
    obtain ⟨j,hj⟩ := ih b (rope_tail h)
    obtain ⟨k,hk⟩ := edge_parity (rope_cons_ne h) p
    exact ⟨k+j+δ b p,by rw [degree_cons,hk,hj]; simp; ring⟩

private theorem odd_distinct {a : E} {l : List E} (h : IsRope (a::l))
    (ho : ∃ p, degreeAt (a::l) p = 1) : a ≠ (a::l).getLast (by simp) := by
  intro he
  obtain ⟨p,hp⟩ := ho
  obtain ⟨k,hk⟩ := path_parity l a h p
  rw [← he,hp] at hk
  omega

private theorem inner_visit {a : E} {l : List E} (h : IsRope (a::l)) {p : E}
    (ha : p ≠ a) (hb : p ≠ (a::l).getLast (by simp)) (hp : occupied (a::l) p) :
    2 ≤ degreeAt (a::l) p := by
  obtain ⟨k,hk⟩ := path_parity l a h p
  simp [δ,ha,hb] at hk
  have := (degree_positive_iff h p).mpr hp
  omega

private theorem occ_index (l : List E) (i : ℕ) (h : i+1 < l.length) {p : E}
    (hp : p ∈ segment ℝ l[i] l[i+1]) : occupied l p := by
  have hi : i < (edges l).length := by simp [edges]; omega
  refine ⟨(edges l)[i],List.getElem_mem _,?_⟩
  simpa [edges,List.getElem_zip,List.getElem_tail] using hp

theorem simple_of_degrees {l : List E} (hg : IsRope l) (bound : ∀ p, degreeAt l p ≤ 2)
    (odd : ∃ p, degreeAt l p = 1) : NoSelfIntersection l := by
  induction l with
  | nil => simp [NoSelfIntersection]
  | cons a l ih =>
    cases l with
    | nil => simp [NoSelfIntersection]
    | cons b l =>
      have hr := rope_tail hg
      have hab := rope_cons_ne hg
      have hen := odd_distinct hg odd
      have tailBound (p : E) : degreeAt (b::l) p ≤ 2 := by
        have h := bound p; rw [degree_cons] at h; have := edge_nonneg (a,b) p; omega
      have auxiliary (p : E) (ha : p ∈ segment ℝ a b) (ht : occupied (b::l) p) : p = b := by
        by_contra hpb
        have h := bound p
        rw [degree_cons] at h
        by_cases hpa : p = a
        · subst p
          have htail := inner_visit hr hab (by simpa using hen) ht
          rw [edge_at_start hab] at h; omega
        · have htail := (degree_positive_iff hr p).mpr ht
          rw [edge_inner hpa hpb ha] at h; omega
      cases l with
      | nil => simp [NoSelfIntersection]; omega
      | cons c l =>
        have hbc := rope_cons_ne hr
        have degB : degreeAt (b::c::l) b = 1 := by
          have h := bound b
          rw [degree_cons,edge_at_end hab] at h
          have hlo : 1 ≤ degreeAt (b::c::l) b := by
            rw [degree_cons,edge_at_start hbc]; have := degree_nonneg (c::l) b; omega
          omega
        obtain ⟨adj,nonadj⟩ := ih hr tailBound ⟨b,degB⟩
        have notLater (j : ℕ) (hj : j+1 < (b::c::l).length) (hj0 : 1 ≤ j) :
            b ∉ segment ℝ (b::c::l)[j] (b::c::l)[j+1] := by
          obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          intro hb
          have ho := occ_index (c::l) k (by simpa using hj) (p := b) (by simpa using hb)
          have hp := (degree_positive_iff (rope_tail hr) b).mpr ho
          rw [degree_cons,edge_at_start hbc] at degB
          omega
        constructor
        · intro i hi
          cases i with
          | zero =>
            apply Set.Subset.antisymm
            · intro p hp
              exact auxiliary p hp.1 (occ_index (b::c::l) 0 (by simp) hp.2)
            · simp [right_mem_segment,left_mem_segment]
          | succ i => exact adj i (by simpa using hi)
        · intro i j hi hj hij
          cases i with
          | zero =>
            obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
            rw [Set.disjoint_left]
            intro p ha ht
            have hlen : k+1 < (b::c::l).length := by simpa using hj
            have he := auxiliary p ha (occ_index (b::c::l) k hlen ht)
            exact notLater k hlen (by omega) (he ▸ ht)
          | succ i =>
            obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
            exact nonadj i k (by simpa using hi) (by simpa using hj) (by omega)

end
end RopeResearch
end

section
open OMA.S_mo_364543 Set
namespace RopeResearch
noncomputable section

private theorem occupied_iff_index {l : List E} {p : E} : occupied l p ↔
    ∃ (i : ℕ) (hi : i+1 < l.length), p ∈ segment ℝ l[i] l[i+1] := by
  constructor
  · rintro ⟨e,he,hp⟩
    obtain ⟨i,hi,hi'⟩ := List.mem_iff_getElem.mp he
    have h : i+1 < l.length := by simp [edges] at hi; omega
    refine ⟨i,h,?_⟩
    rw [← hi'] at hp
    simpa [edges,List.getElem_zip,List.getElem_tail] using hp
  · rintro ⟨i,hi,hp⟩
    have h : i < (edges l).length := by simp [edges]; omega
    exact ⟨(edges l)[i],List.getElem_mem _,by simpa [edges,List.getElem_zip,List.getElem_tail] using hp⟩

private theorem degree_zero {l : List E} (hr : IsRope l) {p : E} (hn : ¬ occupied l p) :
    degreeAt l p = 0 := by
  have := mt (degree_positive_iff hr p).mp hn
  have := degree_nonneg l p
  omega

private theorem first_inter {a b : E} {l : List E} (hs : NoSelfIntersection (a::b::l))
    {p : E} (hp : p ∈ segment ℝ a b) (ht : occupied (b::l) p) : p=b := by
  obtain ⟨i,hi,he⟩ := occupied_iff_index.mp ht
  cases i with
  | zero =>
    have h := hs.1 0 (by simp only [List.length_cons] at hi ⊢; omega)
    have hm : p ∈ segment ℝ a b ∩ segment ℝ (b::l)[0] (b::l)[1] := ⟨hp,he⟩
    change segment ℝ a b ∩ segment ℝ (b::l)[0] (b::l)[1] = {b} at h
    rw [h] at hm; exact hm
  | succ i =>
    exact False.elim (Set.disjoint_left.mp (hs.2 0 (i+2) (by simp) (by simp only [List.length_cons] at hi ⊢; omega) (by omega)) hp he)

private theorem tail_simple {a : E} {l : List E} (h : NoSelfIntersection (a::l)) : NoSelfIntersection l :=
  ⟨fun i hi => h.1 (i+1) (by simp only [List.length_cons] at hi ⊢; omega),fun i j hi hj hij =>
    h.2 (i+1) (j+1) (by simp only [List.length_cons] at hi ⊢; omega) (by simp only [List.length_cons] at hj ⊢; omega) (by omega)⟩

theorem first_degree_one {a b : E} {l : List E} (hr : IsRope (a::b::l))
    (hs : NoSelfIntersection (a::b::l)) : degreeAt (a::b::l) a = 1 := by
  have hab : a ≠ b := hr 0 (by simp)
  have htail : IsRope (b::l) := fun i hi => hr (i+1) (by simp only [List.length_cons] at hi ⊢; omega)
  have hn : ¬occupied (b::l) a := fun ht => hab (first_inter hs (left_mem_segment ..) ht)
  rw [degree_cons,degree_zero htail hn]
  simp [edgeDegree,hab,left_mem_segment]

theorem degree_bound_of_simple {l : List E} (hr : IsRope l) (hs : NoSelfIntersection l) (p : E) :
    degreeAt l p ≤ 2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      have hab : a ≠ b := hr 0 (by simp)
      have htail : IsRope (b::l) := fun i hi => hr (i+1) (by simp only [List.length_cons] at hi ⊢; omega)
      have t := tail_simple hs
      rw [degree_cons]
      by_cases hp : p ∈ segment ℝ a b
      · by_cases he : p = b
        · subst p
          cases l with
          | nil => simp [edgeDegree,hp,hab.symm]
          | cons c l => rw [first_degree_one htail t]; simp [edgeDegree,hp,hab.symm]
        · rw [degree_zero htail (fun h => he (first_inter hs hp h))]
          unfold edgeDegree; split_ifs <;> decide
      · simpa [edgeDegree,hp] using ih htail t

theorem simple_transfers {γ η : List E} (hg : IsRope γ) (he : IsRope η)
    (hs : NoSelfIntersection γ) (hd : degreeAt γ = degreeAt η) : NoSelfIntersection η := by
  have small (hz : ∀ p, degreeAt γ p = 0) : NoSelfIntersection η := by
    cases η with
    | nil => simp [NoSelfIntersection]
    | cons a l =>
      cases l with
      | nil => simp [NoSelfIntersection]
      | cons b l =>
        have hp := (degree_positive_iff he a).mpr (occupied_iff_index.mpr ⟨0,by simp,left_mem_segment ..⟩)
        rw [← hd,hz] at hp; omega
  cases γ with
  | nil => exact small (by simp)
  | cons a l =>
    cases l with
    | nil => exact small (by simp)
    | cons b l =>
      apply simple_of_degrees he (fun p => hd ▸ degree_bound_of_simple hg hs p)
      exact ⟨a,hd ▸ first_degree_one hg hs⟩

end
end RopeResearch
end

section
open OMA.S_mo_364543 Set Metric
namespace RopeResearch
noncomputable section

private theorem approximate_independent {I : Type*} [Fintype I] (hcard : Fintype.card I ≤ 4)
    (x : I → E) (r : ℝ) (hr : 0 < r) :
    ∃ z : I → E, AffineIndependent ℝ z ∧ ∀ i, dist (z i) (x i) < r := by
  classical
  obtain ⟨b⟩ : Nonempty (AffineBasis (Fin 4) ℝ E) :=
    AffineBasis.exists_affineBasis_of_finiteDimensional (by simp [finrank_euclideanSpace])
  obtain ⟨f⟩ : Nonempty (I ↪ Fin 4) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  have step (s : Finset I) : ∃ z : I → E, AffineIndependent ℝ z ∧ ∀ i ∈ s, dist (z i) (x i) < r := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,b.ind.comp_embedding f,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨z,hz,close⟩ := ih
      let A := affineSpan ℝ (z '' {j | j ≠ i})
      have heq : (Set.univ \ {i} : Set I) = {j | j ≠ i} := by ext j; simp
      have hnot : z i ∉ A := by simpa only [heq,A] using hz.notMem_affineSpan_sdiff i Set.univ
      obtain ⟨v,hv,hout⟩ : ∃ v ∈ ball (x i) r, v ∉ A := by
        by_contra! h
        have ha : affineSpan ℝ (ball (x i) r) ≤ A := affineSpan_le.mpr h
        rw [isOpen_ball.affineSpan_eq_top ⟨x i,mem_ball_self hr⟩] at ha
        exact hnot (ha (AffineSubspace.mem_top ℝ E (z i)))
      refine ⟨_,hz.affineIndependent_update_of_notMem_affineSpan hout,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simpa using hv
      · have hj' : j ≠ i := fun h => hi (h ▸ hj)
        simpa [Function.update_of_ne hj'] using close j hj
  simpa using step Finset.univ

def shortIndependent {n : ℕ} (s : Finset (Fin n)) : Set (Fin n → E) :=
  {x | AffineIndependent ℝ (fun i : s => x i.val)}

theorem open_short {n : ℕ} (s : Finset (Fin n)) : IsOpen (shortIndependent s) :=
  (isOpen_setOfPred_affineIndependent (𝕜 := ℝ) (E := E)).preimage
    (show Continuous (fun (x : Fin n → E) (i : s) => x i.val) by fun_prop)

theorem dense_short {n : ℕ} (s : Finset (Fin n)) (hs : s.card ≤ 4) : Dense (shortIndependent s) := by
  classical
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨z,hz,hc⟩ := approximate_independent (I := s) (by simpa using hs) (fun i => x i.val) r hr
  let y (i : Fin n) := if h : i ∈ s then z ⟨i,h⟩ else x i
  refine ⟨y,(dist_pi_lt_iff hr).mpr (fun i => ?_),?_⟩
  · by_cases h : i ∈ s
    · simpa [y,h] using hc ⟨i,h⟩
    · simpa [y,h] using hr
  · simpa [shortIndependent,y] using hz

def regularSet (n : ℕ) : Set (Fin n → E) := ⋂ s : {s : Finset (Fin n) // s.card ≤ 4}, shortIndependent s.val

theorem regular_open (n : ℕ) : IsOpen (regularSet n) := isOpen_iInter_of_finite (fun s => open_short s.val)
theorem regular_dense (n : ℕ) : Dense (regularSet n) := dense_iInter_of_isOpen (fun s => open_short s.val) (fun s => dense_short s.val s.property)

end
end RopeResearch
end

section
open OMA.S_mo_364543 Set
namespace RopeResearch
noncomputable section

theorem regular_injective {n : ℕ} {x : Fin n → E} (hx : x ∈ regularSet n) : Function.Injective x := by
  classical
  intro i j h
  let s : Finset (Fin n) := {i,j}
  have hc : s.card ≤ 4 := by
    have := Finset.card_insert_le i {j}; simp [s] at *; omega
  have H := mem_iInter.mp hx ⟨s,hc⟩
  have hi : i ∈ s := by simp [s]
  have hj : j ∈ s := by simp [s]
  exact congrArg Subtype.val ((show AffineIndependent ℝ (fun q : s => x q.val) from H).injective
    (show (fun q : s => x q.val) ⟨i,hi⟩ = (fun q : s => x q.val) ⟨j,hj⟩ from h))

private theorem pair_inter {n : ℕ} {x : Fin n → E} (hx : x ∈ regularSet n) (a b c d : Fin n) :
    segment ℝ (x a) (x b) ∩ segment ℝ (x c) (x d) =
      convexHull ℝ (x '' (({a,b} : Set (Fin n)) ∩ {c,d})) := by
  classical
  let A : Finset (Fin n) := {a,b}
  let B : Finset (Fin n) := {c,d}
  let s := A ∪ B
  have cardPair (i j : Fin n) : ({i,j} : Finset (Fin n)).card ≤ 2 := by
    simpa using Finset.card_insert_le i {j}
  have hc : s.card ≤ 4 := (Finset.card_union_le A B).trans (Nat.add_le_add (cardPair a b) (cardPair c d))
  have H : AffineIndependent ℝ (fun q : s => x q.val) := mem_iInter.mp hx ⟨s,hc⟩
  have ran : Set.range (fun q : s => x q.val) = (s.image x : Set E) := by
    ext p
    simp only [Set.mem_range,Finset.mem_coe,Finset.mem_image,Subtype.exists,exists_prop]
  have H' : AffineIndependent ℝ ((↑) : ↥(s.image x) → E) := by
    have := H.range
    rw [ran] at this
    exact this
  have K := H'.convexHull_inter (Finset.image_subset_image (show A ⊆ s from Finset.subset_union_left))
    (Finset.image_subset_image (show B ⊆ s from Finset.subset_union_right))
  have hset : x '' ((A : Set (Fin n)) ∩ B) = (A.image x : Set E) ∩ (B.image x : Set E) := by
    rw [Set.image_inter (regular_injective hx)]; simp
  rw [← convexHull_pair,← convexHull_pair]
  simpa [A,B] using (K.symm.trans (congrArg (convexHull ℝ) hset.symm))

theorem regular_isRope {n : ℕ} {x : Fin n → E} (hx : x ∈ regularSet n) : IsRope (List.ofFn x) := by
  intro i h
  have hj : i+1 < n := by simpa using h
  intro he
  have he' : x ⟨i,by omega⟩ = x ⟨i+1,hj⟩ := by simpa using he
  have hh := congrArg Fin.val (regular_injective hx he')
  change i = i+1 at hh
  omega

theorem regular_simple {n : ℕ} {x : Fin n → E} (hx : x ∈ regularSet n) : NoSelfIntersection (List.ofFn x) := by
  classical
  constructor
  · intro i hi
    have hn : i+2<n := by simpa using hi
    let a : Fin n := ⟨i,by omega⟩
    let b : Fin n := ⟨i+1,by omega⟩
    let c : Fin n := ⟨i+2,hn⟩
    have hac : a ≠ c := by simp [a,c,Fin.ext_iff]
    have sets : ({a,b} : Set (Fin n)) ∩ {b,c} = {b} := by
      ext j; simp only [Set.mem_inter_iff,Set.mem_insert_iff,Set.mem_singleton_iff]; grind
    simp only [List.getElem_ofFn]
    change segment ℝ (x a) (x b) ∩ segment ℝ (x b) (x c) = {x b}
    rw [pair_inter hx,sets]; simp
  · intro i j hi hj hij
    have hi' : i+1<n := by simpa using hi
    have hj' : j+1<n := by simpa using hj
    let a : Fin n := ⟨i,by omega⟩
    let b : Fin n := ⟨i+1,hi'⟩
    let c : Fin n := ⟨j,by omega⟩
    let d : Fin n := ⟨j+1,hj'⟩
    have sets : ({a,b} : Set (Fin n)) ∩ {c,d} = ∅ := by
      ext k
      simp only [Set.mem_inter_iff,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_empty_iff_false,iff_false]
      rintro ⟨h|h,g|g⟩ <;> have H := congrArg Fin.val (h.symm.trans g) <;> dsimp [a,b,c,d] at H <;> omega
    simp only [List.getElem_ofFn]
    change Disjoint (segment ℝ (x a) (x b)) (segment ℝ (x c) (x d))
    rw [Set.disjoint_iff_inter_eq_empty,pair_inter hx,sets]; simp

end
end RopeResearch
end

namespace RopeResearch
open OMA.S_mo_364543
/-- An explicit good set, independent of the competing rope and its force. -/
def goodRopes (n : ℕ) := regularSet n ∩ stablePlacements n

theorem goodRopes_dense (n : ℕ) : Dense (goodRopes n) :=
  (regular_dense n).inter_of_isOpen_left (stablePlacements_dense n) (regular_open n)

theorem goodRopes_safe {n : ℕ} {x : Fin n → E} (hx : x ∈ goodRopes n) :
    IsRope (List.ofFn x) ∧ ∀ η : List E, IsRope η →
      force (List.ofFn x) = force η → NoSelfIntersection η := by
  have hr := regular_isRope hx.1
  refine ⟨hr,fun η he H => ?_⟩
  exact simple_transfers hr he (regular_simple hx.1) (stable_equal_degrees n hx.2 hr η he H)

end RopeResearch

theorem OMA.solution : type_of% @OMA.S_mo_364543.main := by
  intro n
  exact ⟨RopeResearch.goodRopes n, RopeResearch.goodRopes_dense n,
    fun _ hx => RopeResearch.goodRopes_safe hx⟩
