import LineCharges
import Cuts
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

#print axioms dense_equal_strands
end
end RopeResearch
