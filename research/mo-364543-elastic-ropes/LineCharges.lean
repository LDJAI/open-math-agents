import Transport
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

#print axioms dense_line_charge
end
end RopeResearch
