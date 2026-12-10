import Mathlib.Tactic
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

#print axioms count_eq_of_charge_eq
end RopeResearch
