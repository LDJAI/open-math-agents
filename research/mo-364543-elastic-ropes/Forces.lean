import Variational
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

#print axioms competitor_minimizes
#print axioms length_eq_of_force_eq
end
end RopeResearch
