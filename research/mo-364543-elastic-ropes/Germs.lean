import Strands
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

#print axioms dense_equal_degrees

end
end RopeResearch
