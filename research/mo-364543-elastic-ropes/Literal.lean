import Rope
namespace RopeResearch
open OMA.S_mo_364543
private noncomputable def w : E := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

private theorem w_ne : w ≠ 0 := by
  simp [w]

private theorem twice_ne : (2 : ℝ) • w ≠ 0 := by simp [w_ne]

private theorem w_ne_twice : w ≠ (2 : ℝ) • w := by
  rw [two_smul]
  intro h
  have : w = 0 := by simpa using (add_right_inj w).mp (show w + 0 = w + w by simpa using h).symm
  exact w_ne this

private theorem generic_two {a b : E} (h : a ≠ b) : IsGeneric [a,b] := by
  unfold IsGeneric
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil]
  refine ⟨by simp [h], ?_, ?_⟩
  · rintro x (rfl | rfl) y (rfl | rfl) z (rfl | rfl) <;> tauto
  · rintro x (rfl | rfl) y (rfl | rfl) z (rfl | rfl) v hv <;> tauto

private theorem collinear_triple : Collinear ℝ ({0,w,(2 : ℝ) • w} : Set E) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨0,w,?_⟩
  intro p hp
  rcases hp with rfl | rfl | h
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · have : p = (2 : ℝ) • w := h
    exact ⟨2, by simp [this]⟩

private theorem force_subdivision :
    force [0,(2 : ℝ) • w] = force [0,w,(2 : ℝ) • w] := by
  have h : (2 : ℝ) • w - w = w := by rw [two_smul]; abel
  have d : direction 0 ((2 : ℝ) • w) = direction 0 w := by
    simp [direction, norm_smul, smul_smul, mul_comm]
  have d' : direction w ((2 : ℝ) • w) = direction 0 w := by simp [direction,h]
  funext z
  classical
  simp [force, d, d', ← add_smul]

/-- Full disproof of the literal general-position implication in the source. -/
theorem literal_disproof : ¬ (∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    force γ = force γ' → IsGeneric γ') := by
  intro H
  have ha : IsRope [0,(2 : ℝ) • w] := by
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst i
    exact twice_ne.symm
  have hb : IsRope [0,w,(2 : ℝ) • w] := by
    intro i hi
    have hi2 : i ≤ 1 := by simp at hi; omega
    interval_cases i
    · exact w_ne.symm
    · exact w_ne_twice
  have hg := H _ _ ha hb (generic_two twice_ne.symm) force_subdivision
  exact (hg.2.1 0 (by simp) w (by simp) _ (by simp)
    w_ne.symm twice_ne.symm w_ne_twice) collinear_triple

#print axioms literal_disproof
end RopeResearch
