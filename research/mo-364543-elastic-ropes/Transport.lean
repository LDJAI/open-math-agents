import ObservedLengths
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

#print axioms dense_force_transport
end
end RopeResearch
