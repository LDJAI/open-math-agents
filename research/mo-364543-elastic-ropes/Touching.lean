import Forces
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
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

#print axioms force_eq_of_touching
end
end RopeResearch
