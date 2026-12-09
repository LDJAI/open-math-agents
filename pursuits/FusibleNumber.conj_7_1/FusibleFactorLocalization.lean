import Mathlib

namespace FusibleNumber

-- Exact upstream inductive definition, reproduced so this partial result can be
-- checked independently of the formal-conjectures repository.
inductive IsFusible : ℚ → Prop
  | zero : IsFusible 0
  | fuse (a b : ℚ) : IsFusible a → IsFusible b → |a - b| < 1 →
      IsFusible ((a + b + 1) / 2)

end FusibleNumber

namespace FusibleFactorLocalization

open Set
open FusibleNumber

theorem isFusible_nonneg {q : ℚ} (hq : IsFusible q) : 0 ≤ q := by
  induction hq with
  | zero => norm_num
  | fuse a b _ _ _ iha ihb => linarith

theorem exists_ordered_representation {q : ℚ} (hq : IsFusible q) (hq_ne : q ≠ 0) :
    ∃ a b : ℚ, IsFusible a ∧ IsFusible b ∧ a ≤ b ∧
      |a - b| < 1 ∧ q = (a + b + 1) / 2 := by
  cases hq with
  | zero => exact (hq_ne rfl).elim
  | fuse a b ha hb hab =>
      by_cases hle : a ≤ b
      · exact ⟨a, b, ha, hb, hle, hab, rfl⟩
      · refine ⟨b, a, hb, ha, le_of_not_ge hle, ?_, ?_⟩
        · simpa [abs_sub_comm] using hab
        · ring

theorem ordered_factors_ge_successor
    {x y a b q : ℚ}
    (_hxy : x < y)
    (ha : IsFusible a) (_hb : IsFusible b)
    (hab : a ≤ b) (hadj : |a - b| < 1)
    (hq : q = (a + b + 1) / 2) (hq_lower : x + 1 ≤ q)
    (hgap : ∀ z, IsFusible z → z ∉ Ioo x y) :
    y ≤ a ∧ y ≤ b := by
  have hxa : x < a := by
    by_contra hnot
    have hax : a ≤ x := le_of_not_gt hnot
    have hba : b < a + 1 := by
      have h := (abs_lt.mp hadj).1
      linarith
    have hq_lt : q < x + 1 := by
      rw [hq]
      linarith
    linarith
  have hya : y ≤ a := by
    by_contra hnot
    exact hgap a ha ⟨hxa, lt_of_not_ge hnot⟩
  exact ⟨hya, hya.trans hab⟩

theorem exists_ordered_representation_above_successor
    {x y q : ℚ}
    (hx : IsFusible x) (hxy : x < y)
    (hgap : ∀ z, IsFusible z → z ∉ Ioo x y)
    (hq : IsFusible q) (hq_lower : x + 1 ≤ q) :
    ∃ a b : ℚ, IsFusible a ∧ IsFusible b ∧ y ≤ a ∧ a ≤ b ∧
      |a - b| < 1 ∧ q = (a + b + 1) / 2 := by
  have hx0 := isFusible_nonneg hx
  have hq_ne : q ≠ 0 := by linarith
  obtain ⟨a, b, ha, hb, hab, hadj, hrepr⟩ := exists_ordered_representation hq hq_ne
  have hfac := ordered_factors_ge_successor hxy ha hb hab hadj hrepr hq_lower hgap
  exact ⟨a, b, ha, hb, hfac.1, hab, hadj, hrepr⟩

end FusibleFactorLocalization

#print axioms FusibleFactorLocalization.exists_ordered_representation_above_successor
