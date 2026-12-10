import Visits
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

#print axioms simple_transfers
end
end RopeResearch
